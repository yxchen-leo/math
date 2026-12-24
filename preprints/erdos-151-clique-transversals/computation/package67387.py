"""Assemble the order-67 387 threshold proof with its dependencies and logs."""
from pathlib import Path
import zipfile,hashlib,ast
def sha(d):return hashlib.sha256(d).hexdigest()
def main():
    root=Path(__file__).resolve().parent
    paths=['67点小余量.md','67点接触降阶.md','67点387.md','package67387.py']+[
        'verify67'+part+ext for part in ('targetcaps','targets','p387') for ext in ('.py','.txt')]
    D={k:(root/k).read_bytes() for k in paths}
    parent='Erdos151Order67-nine-paper.zip'
    D[parent]=(root/parent).read_bytes()
    assert sha(D[parent])=='e25911762fa15b39167d3fe0688f7216a6d58593ff53ce98fa6d36a4ce5f2a4b'
    with zipfile.ZipFile(root/parent)as Z:
        assert Z.testzip() is None
        for k in Z.namelist():
            if k.endswith(('.md','.py','.c')):
                assert (root/k).read_bytes()==Z.read(k)
                D[k]=Z.read(k)
    assert D['verify67targetcaps.txt'].decode().strip().endswith('complete')
    rows=D['verify67p387.txt'].decode().splitlines()
    assert rows[-1]=='total full, initial, final 19715 412 0'
    assert sum(s.startswith(('8 ','9 '))for s in rows)==46
    assert [sum(int(s.split()[-n]) for s in rows if s.startswith(('8 ','9 ')))for n in (3,2,1)]==[19715,412,0]
    marks=D['verify67targets.txt'].decode().splitlines()
    assert len(marks)==24
    assert all(line.startswith('labels ') for line in marks)
    assert len([line for line in marks if 'left' in line])==1
    assert [line for line in marks if 'left' in line][0].startswith('labels 9 3 ')
    for value in D.values():
        assert b'X-'+b'Attempt:' not in value and b'Us'+b'ers\\' not in value
    D['SHA256SUMS.txt']=''.join(sha(D[a])+'  '+a+'\n' for a in sorted(D)).encode()
    p=root/'Erdos151Order67-387-paper.zip'
    with zipfile.ZipFile(p,'w')as Z:
        for name,data in sorted(D.items()):
            Z.writestr(zipfile.ZipInfo(name,(2026,12,13,0,0,0)),data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(p)as Z:
        assert Z.testzip() is None and all(Z.read(a)==d for a,d in D.items())
    print(p.name,len(D),p.stat().st_size,sha(p.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
