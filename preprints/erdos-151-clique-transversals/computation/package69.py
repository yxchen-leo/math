"""Assemble the computation-assisted proof of the order-69 comparison."""
from pathlib import Path
import hashlib,zipfile,sys

def digest(b):
    return hashlib.sha256(b).hexdigest()

def package():
    root=Path(__file__).resolve().parent
    names=['69点证明.md','九到十一点补色.md','临界图等号.md',
           'verify69.py','losscheck.py','links.py','package69.py','loss69.txt']
    names += ['verify69-%d.txt'%i for i in range(4)]
    names += ['核验说明.md','H13证明.md','H14证明.md','72点证明.md','71点证明.md','70点证明.md']
    names += ['Erdos151Order70-verification.zip']
    entries={n:(root/n).read_bytes() for n in names}
    assert digest(entries[names[-1]])=='8fd1302c14c4070f20f70cde22d00ca85e23c939fa9e330b7a0a60b7f46cf7b3'
    rows=[tuple(map(int,y.split()[1:10])) for k,d in entries.items() if k.startswith('verify69-')
          for y in d.decode('utf8').splitlines() if y.startswith('verified ')]
    assert len(set(r[:2] for r in rows))==len(rows)==8
    assert sum(r[5] for r in rows)==920365
    assert sum(r[-1] for r in rows)==1
    for n,t,k,raw,g,w,p,b,f in rows:
        assert f'| {n} | {t} | {k} | {g:,} | {w:,} | {p:,} | {b:,} | {f} |' in entries['九到十一点补色.md'].decode('utf8')
    assert b'(4, 323)' in entries['loss69.txt']
    for s,d in entries.items():
        assert b'X-'+b'Attempt:' not in d and b'Us'+b'ers\\' not in d
        assert b'{{' + b'table}}' not in d
    entries['SHA256SUMS.txt']=''.join(digest(entries[n])+'  '+n+'\n' for n in sorted(entries)).encode()
    out=root/'Erdos151Order69-paper.zip'
    with zipfile.ZipFile(out,'w') as z:
        for k in sorted(entries):
            z.writestr(zipfile.ZipInfo(k,(2026,12,13,0,0,0)),entries[k],zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(out) as z:
        assert not z.testzip()
        assert all(z.read(k)==v for k,v in entries.items())
    print(out.name,len(entries),out.stat().st_size,digest(out.read_bytes()))
if __name__=='__main__':
    if not __debug__:sys.exit('Enable assertions.')
    package()
