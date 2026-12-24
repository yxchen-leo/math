"""Assemble the order-67 degree-ten proof with its dependencies and logs."""
from pathlib import Path
import zipfile,hashlib,ast
def sha(d):return hashlib.sha256(d).hexdigest()
def main():
    root=Path(__file__).resolve().parent
    paths=['67点十度.md','67点十度接触.md','package67ten.py']+[
        'verify67ten'+part+ext for part in ('local','rows','397') for ext in ('.py','.txt')]
    D={k:(root/k).read_bytes() for k in paths}
    parent='Erdos151Order67-high-paper.zip'
    D[parent]=(root/parent).read_bytes()
    assert sha(D[parent])=='05765d61d45e1fea9e76b7e46d425b6c928ac0d2091f0ffbb83d2e418d6fd7cc'
    with zipfile.ZipFile(root/parent)as Z:
        assert Z.testzip() is None
        for k in Z.namelist():
            if k.endswith(('.md','.py','.c')):
                assert (root/k).read_bytes()==Z.read(k)
                D[k]=Z.read(k)
    log=D['verify67tenlocal.txt'].decode('utf8').splitlines()
    lines=D['67点十度.md'].decode('utf8').splitlines()
    keys=[]
    for line in log:
        if line.startswith('graphs '):_,t,total,sub=line.split()
        if line.startswith('10 '):
            _,k,_,rest=line.split(' ',3)
            count=ast.literal_eval(rest.split(']')[0]+']')
        if line.startswith('FINAL '):
            _,_,t2,k2,_,rest=line.split(' ',5)
            assert (t,k)==(t2,k2)
            nums=ast.literal_eval(rest.split(')')[0]+')')
            assert nums[3:]==(0,0) and nums[0]==count[-1]
            vals=[t,k,total,sub]+[f'{x:,}' for x in count[:1]+list(nums[:4])]
            assert '| '+' | '.join(vals)+' |' in lines
            keys.append(int(t))
    assert keys==[32,34,36,38,40,42]
    rows=D['verify67tenrows.txt'].decode().splitlines()
    assert rows[-1].startswith('complete')
    checks=0
    for line in rows:
        if not line.startswith('row test '):continue
        meta,z=line.split(' Counter(')
        g=ast.literal_eval(meta[9:meta.index(')')+1])
        b,L,k,n=map(int,meta.split(')')[-1].split())
        counts=ast.literal_eval(z.split('})')[0]+'}')
        assert n==sum(counts.values())
        best=max(sum(x)for x in counts if isinstance(x,tuple))
        assert best<4 and (b!=8 or best<3 or counts[(0,3)]==103)
        if best==3:assert [q for q in counts if sum(q)==3]==[(0,3)]
        assert any(line.endswith(f'| {b} | {k:,} | {n:,} | {best} |')for line in lines)
        checks+=1
    assert checks==5
    cases=0
    for line in D['verify67ten397.txt'].decode().splitlines():
        if not line.startswith('extra '):continue
        meta,z=line.split(' Counter(')
        counts=ast.literal_eval(z.split('})')[0]+'}')
        n=int(meta.split()[-1]);assert n==sum(counts.values())
        vals=[n]+[counts.get(k,0)for k in ['missed','bound',1,2]]
        assert any(line.endswith('| '+' | '.join(f'{x:,}' for x in vals)+' |')for line in lines)
        cases+=1
    assert cases==3
    for value in D.values():
        assert b'X-'+b'Attempt:' not in value and b'Us'+b'ers\\' not in value
    D['SHA256SUMS.txt']=''.join(sha(D[a])+'  '+a+'\n' for a in sorted(D)).encode()
    p=root/'Erdos151Order67-ten-paper.zip'
    with zipfile.ZipFile(p,'w')as Z:
        for name,data in sorted(D.items()):
            Z.writestr(zipfile.ZipInfo(name,(2026,12,13,0,0,0)),data,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(p)as Z:
        assert Z.testzip() is None and all(Z.read(a)==d for a,d in D.items())
    print(p.name,len(D),p.stat().st_size,sha(p.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
