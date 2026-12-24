"""Assemble the order-67 386 threshold proof with its dependencies and logs."""
from pathlib import Path
import zipfile,hashlib,ast
def sha(d):return hashlib.sha256(d).hexdigest()
def main():
    root=Path(__file__).resolve().parent
    paths=['67点386无接触.md','67点386.md','67点异目标.md','67点398.md',
           'package67386.py','verify67row.c']+[
           'verify67'+part+ext for part in ('low','extra','407','mark386') for ext in ('.py','.txt')]
    D={k:(root/k).read_bytes() for k in paths}
    parent='Erdos151Order67-387-paper.zip'
    D[parent]=(root/parent).read_bytes()
    assert sha(D[parent])=='b9744d82e7de0c289b3e433c34bb251f7d366ff7e467d7e5054b995f1f72649b'
    with zipfile.ZipFile(root/parent)as Z:
        assert Z.testzip() is None
        for k in Z.namelist():
            if k.endswith(('.md','.py','.c')):
                assert (root/k).read_bytes()==Z.read(k)
                D[k]=Z.read(k)
    for part in ('extra','407','mark386'):
        assert D['verify67'+part+'.txt'].decode().strip().endswith('complete')
    marks=D['verify67mark386.txt'].decode().splitlines()
    assert len([a for a in marks if a.startswith('marked ')])==24
    assert [int(a.split()[5])for a in marks if a.startswith('marked ')]==[38,2]+22*[0]
    rows=D['verify67low.txt'].decode().splitlines()
    assert sum(a.startswith('totals ') and a.endswith('joint 0')for a in rows)==4
    assert 'totals 8 [7606, 2592, 486, 114, 50, 50] joint 0' in rows
    assert 'totals 9 [19572, 807, 108, 12, 5, 0] joint 0' in rows
    for value in D.values():
        assert b'X-'+b'Attempt:' not in value and b'Us'+b'ers\\' not in value
    D['SHA256SUMS.txt']=''.join(sha(D[a])+'  '+a+'\n' for a in sorted(D)).encode()
    p=root/'Erdos151Order67-386-paper.zip'
    with zipfile.ZipFile(p,'w')as Z:
        for name,data in sorted(D.items()):
            Z.writestr(zipfile.ZipInfo(name,(2026,12,13,0,0,0)),data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(p)as Z:
        assert Z.testzip() is None and all(Z.read(a)==d for a,d in D.items())
    print(p.name,len(D),p.stat().st_size,sha(p.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
