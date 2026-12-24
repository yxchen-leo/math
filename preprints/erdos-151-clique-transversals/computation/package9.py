"""Build and check the small degree-nine splitting proof archive."""
from pathlib import Path
import hashlib, zipfile, ast

def sha(b):
    return hashlib.sha256(b).hexdigest()

def package():
    root=Path(__file__).resolve().parent
    files=['九度可分性.md','verify9.py','links.py','verify9.txt','package9.py']
    entries={f:(root/f).read_bytes() for f in files}
    doc=entries[files[0]].decode('utf8')
    rows=tuple(tuple(map(int,k.split())) for k in doc.split('~~~text')[1].split('~~~')[0].strip().splitlines())
    tree=ast.parse(entries['verify9.py'])
    [(name,A)]=[(s.targets[0].id,ast.literal_eval(s.value)) for s in tree.body if isinstance(s,ast.Assign) and s.targets[0].id=='WEIGHTS']
    assert rows==A
    assert entries['verify9.txt'].decode('utf8').splitlines()==[
        'triangles 1728 0 390', 'links [(8, 7), (9, 53)]', 'first filter 1773 1680',
        'reverse filter 1638', 'reverse filter 1630', 'local scores 508 1122 6183',
        'integer certificate verified']
    for k,data in entries.items():
        assert b'X-'+b'Attempt:' not in data and b'Us'+b'ers\\' not in data
    entries['SHA256SUMS.txt']=''.join(sha(entries[n])+'  '+n+'\n' for n in sorted(entries)).encode()
    out=root/'Erdos151Degree9-paper.zip'
    with zipfile.ZipFile(out,'w') as z:
        for k in sorted(entries):
            z.writestr(zipfile.ZipInfo(k,(2026,12,13,0,0,0)),entries[k],zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(out) as z:
        assert not z.testzip()
        assert all(z.read(k)==v for k,v in entries.items())
    print(out.name,len(entries),out.stat().st_size,sha(out.read_bytes()))

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    package()
