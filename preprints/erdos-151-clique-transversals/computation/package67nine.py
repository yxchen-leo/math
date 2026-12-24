"""Assemble the order-67 degree-nine proof with its dependencies and logs."""
from pathlib import Path
import zipfile,hashlib,ast
def sha(d):return hashlib.sha256(d).hexdigest()
def main():
    root=Path(__file__).resolve().parent
    paths=['67点九度上界.md','67点九度双组.md','package67nine.py','verify67pair.c']+[
        'verify67'+part+ext for part in ('nine','ninepairs','pair_cross') for ext in ('.py','.txt')]
    D={k:(root/k).read_bytes() for k in paths}
    parent='Erdos151Order67-ten-paper.zip'
    D[parent]=(root/parent).read_bytes()
    assert sha(D[parent])=='d6329c256d129eb4b323d4be11a810bc1e95b041947c73e2b2615ed1ec63555d'
    with zipfile.ZipFile(root/parent)as Z:
        assert Z.testzip() is None
        for k in Z.namelist():
            if k.endswith(('.md','.py','.c')):
                assert (root/k).read_bytes()==Z.read(k)
                D[k]=Z.read(k)
    assert D['verify67nine.txt'].decode().strip().endswith('complete')
    rows=D['verify67ninepairs.txt'].decode().splitlines()
    assert rows[-1]=='total full, initial, final 5292 100 0'
    assert sum(s.startswith(('8 ','9 '))for s in rows)==16
    assert [sum(int(s.split()[-n]) for s in rows if s.startswith(('8 ','9 ')))for n in (3,2,1)]==[5292,100,0]
    assert D['verify67pair_cross.txt'].decode().splitlines()[-1].startswith('total 792 ')
    for value in D.values():
        assert b'X-'+b'Attempt:' not in value and b'Us'+b'ers\\' not in value
    D['SHA256SUMS.txt']=''.join(sha(D[a])+'  '+a+'\n' for a in sorted(D)).encode()
    p=root/'Erdos151Order67-nine-paper.zip'
    with zipfile.ZipFile(p,'w')as Z:
        for name,data in sorted(D.items()):
            Z.writestr(zipfile.ZipInfo(name,(2026,12,13,0,0,0)),data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(p)as Z:
        assert Z.testzip() is None and all(Z.read(a)==d for a,d in D.items())
    print(p.name,len(D),p.stat().st_size,sha(p.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
