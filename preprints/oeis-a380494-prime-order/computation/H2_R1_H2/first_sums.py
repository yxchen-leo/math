"""Extract T(s) from the checked 107/109 run. Use after verify.py --both."""
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HOME=Path(__file__).resolve().parent
SOURCE=HOME.parent/"107_109"/"直接核验"
sys.path.insert(0,str(SOURCE))
from prime_positions import collect
from verify import check_row, init_audit, compile_c, require


def main():
    rows=[json.loads(t) for f in ("checkpoints","later")
          for t in (SOURCE/(f+".jsonl")).read_text(encoding="ascii").splitlines()]
    jobs=[]
    for i,b in enumerate(rows):
        check_row(b,b[0]>=335531486919)
        if i and any(p and not q for p,q in zip(b[124:],rows[i-1][124:])):
            jobs.append((i,rows[i-1],b))
    events={}
    with TemporaryDirectory(dir=HOME if sys.platform=="win32" else None) as tmp:
        path=compile_c("record", Path(tmp))
        with ProcessPoolExecutor(3,initializer=init_audit,initargs=(path,)) as pool:
            for job, data in zip(jobs,pool.map(collect,jobs)):
                print("replayed",job[0],min(data)-1,max(data)-1,flush=True)
                for d,(n,x,e,y) in data.items():
                    require(d-1 not in events,"repeated first use")
                    events[d-1]=(n-1,x,e)
    b=rows[-1]
    require(b[2]==109 and 108 not in events,"expected final 108 trigger")
    events[108]=(b[0],b[1],b[3])
    require(set(events)==set(range(1,109)),"incomplete set of digit sums")
    with open(HOME/"first_sums.tsv","w",encoding="ascii",newline="") as f:
        f.write("sum\tfirst_index\tterm\tdriver\n")
        for s in sorted(events):
            n,x,d=events[s]
            require(sum(map(int,str(x)))==s and (not d or x%d==0),"bad digit sum")
            f.write(f"{s}\t{n}\t{x}\t{d}\n")
    for gap in (1,2,4,6):
        bad=[s for s in range(1,109-gap) if events[s][0]>events[s+gap][0]]
        print("Inversions",gap,bad)
    print("Smallest ratio",min((events[s+2][0]/events[s][0],s) for s in range(2,107,2)))

if __name__=="__main__":
    main()
