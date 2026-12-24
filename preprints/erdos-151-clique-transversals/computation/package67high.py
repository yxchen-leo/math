"""Recreate the offline bundle for the two order-67 reductions."""
from pathlib import Path
import hashlib,zipfile,re,ast
def sha(d):return hashlib.sha256(d).hexdigest()
def main():
    root=Path(__file__).resolve().parent
    paths=['67点十二度.md','67点回退.md','67点十一度.md','peel67.c','package67high.py',
           'verify67twelve.py','verify67twelve.txt','verify67eleven.py','verify67eleven.txt']
    D={k:(root/k).read_bytes() for k in paths}
    parents={'Erdos151Order68-paper.zip':'48cfddf4731f3eb5ff92ac4d1ac3c040353ddea6adf24ecf6cba81f8024fc833',
             'Erdos151Strict-paper.zip':'a204bd1fe7dc633e4b2f75f8e95a6f3304d5f1bf16f582a5539da9e1f93deb7b'}
    for name,s in parents.items():
        D[name]=(root/name).read_bytes()
        assert sha(D[name])==s
        with zipfile.ZipFile(root/name)as Z:
            assert Z.testzip() is None
            for k in Z.namelist():
                if k.endswith(('.md','.py')):
                    assert (root/k).read_bytes()==Z.read(k)
                    D[k]=Z.read(k)
    assert b'complete 68721 2614649 9 0' in D['verify67twelve.txt']
    log=D['verify67eleven.txt'].decode('utf8').splitlines()
    lines=D['67点十一度.md'].decode('utf8').splitlines()
    keys=[]
    for line in log:
        if line.startswith('11 '):
            a,b,c,rest=line.split(' ',3)
            counts=ast.literal_eval(rest.split(']')[0]+']')
            assert counts[6]==counts[7] and all(y<=x for x,y in zip(counts,counts[1:]))
        if line.startswith('FINAL '):
            _,a2,t,b2,c2,rest=line.split(' ',5)
            assert (a,b,c)==(a2,b2,c2)
            nums=ast.literal_eval(rest.split(')')[0]+')')
            assert nums[-1]==0 and nums[0]==counts[-1]
            vals=[t,b,'是' if int(c) else '否']+[f'{x:,}' for x in counts[:3]+list(nums)]
            assert '| '+' | '.join(vals)+' |' in lines
            keys.append((int(t),int(b),int(c)))
    assert sorted(keys)==[(34,5,0),(34,6,6),(36,3,0),(36,4,6),(38,1,0),(38,2,6),(40,0,6)]
    for value in D.values():
        assert b'X-'+b'Attempt:' not in value and b'Us'+b'ers\\' not in value
    D['SHA256SUMS.txt']=''.join(sha(D[a])+'  '+a+'\n' for a in sorted(D)).encode()
    p=root/'Erdos151Order67-high-paper.zip'
    with zipfile.ZipFile(p,'w')as Z:
        for a in sorted(D):
            Z.writestr(zipfile.ZipInfo(a,(2026,12,13,0,0,0)),D[a],zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(p)as Z:
        assert Z.testzip() is None and all(Z.read(a)==d for a,d in D.items())
    print(p.name,len(D),p.stat().st_size,sha(p.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
