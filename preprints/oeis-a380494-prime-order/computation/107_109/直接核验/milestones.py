"""Verify three local details, using the endpoints of the main certificate."""
import csv
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from timing import following
from verify import HERE, check_row, require, compile_c, init_audit, audit_interval

def read(name):
    return [json.loads(s) for s in (HERE/(name+".jsonl")).read_text(encoding="ascii").splitlines()]

def advance(a):
    # Direct implementation with no block sieve and no endpoint cap.
    d=a[2]
    x=following(a[124:],d)
    b=a.copy()
    b[:4]=[a[0]+1,x,1+sum(map(int,str(x))),d]
    b[4+d]+=1
    b[124+d]=x
    return b

def tail(a,end,prime,file):
    path=[a[:4]]
    for _ in range(23):
        require(a[2]!=109 and (prime==109 or a[2]!=107),"earlier trigger in tail")
        a=advance(a)
        path.append(a[:4])
    require(a==end and a[2]==prime,"end of tail")
    b=advance(a)
    require(b[1]==prime,"wrong prime")
    path.append(b[:4])
    with open(HERE/file,encoding="utf-8-sig",newline="") as stream:
        table=csv.reader(stream,delimiter="\t")
        next(table)
        require(path==[list(map(int,row)) for row in table],"tail file mismatch")
    print(prime,"last three terms",path[-3:])
    return b

def main():
    begin=read("checkpoints")
    later=read("later")
    u,v,w=read("milestones")
    check_row(u)
    check_row(v,True)
    check_row(w,True)
    first=tail(u,begin[-1],107,"末段逐项核对.tsv")
    require(first==later[0],"joining the traces")
    last=tail(w,later[-1],109,"109前逐项核对.tsv")
    B=899_999_999_838
    k=next(i for i,z in enumerate(later) if z[187]>B)
    require(k>0 and later[k-1][0]<v[0]<later[k][0],"milestone bracket")
    z=advance(v)
    require(v[187]<=B and v[2]==63 and z[187]>B,"crossing")
    print("First driver-63 output above",B,v[:4],z[:4])
    print("Distances from 107 to this crossing and to 109",
          z[0]-first[0],last[0]-first[0],flush=True)
    with TemporaryDirectory(dir=HERE if sys.platform=="win32" else None) as tmp:
        for stem,pairs in [("audit",[(begin[-2],u)]),
                           ("after107",[(later[k-1],v),(z,later[k]),(later[-2],w)])]:
            path=compile_c(stem,Path(tmp))
            jobs=[(i,a,b) for i,(a,b) in enumerate(pairs)]
            with ProcessPoolExecutor(2,initializer=init_audit,initargs=(path,)) as pool:
                for i,n in pool.map(audit_interval,jobs):
                    print("replayed",pairs[i][0][0],"to",n,flush=True)
    print("Additional milestones agree with the main certificate")

if __name__=="__main__":main()
