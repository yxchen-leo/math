"""Checks for Sahi special cases. Collection version with archived digit lemma.  Python 3.11+. Inputs are local files only."""
import argparse, hashlib, os, re, subprocess, sys, tempfile, zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
C = ROOT / "computations"
V = ROOT / "verification"


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def read_numbers(s):
    return [tuple(int(a) for a in re.findall(r"\d+", line))
            for line in s.splitlines() if line.startswith("PASS")]


def packed(s):
    return [tuple(map(int, x.split()[1:5])) for x in s.splitlines() if x.startswith("verified ")]


def check():
    for row in (V/"SHA256SUMS").read_text(encoding="utf-8").splitlines():
        sha, name = row.split("  ",1)
        f = (ROOT/name).resolve()
        need(f.is_relative_to(ROOT) and hashlib.sha256(f.read_bytes()).hexdigest()==sha,name)
    m = read_numbers((V/"fair5out.txt").read_text())
    a = [(i,j,x,y) for i,j,z,x,y,q,b in m]
    need(a==packed((V/"packed5.txt").read_text()),"five-bit counts")
    need([sum(t) for t in zip(*m)][1:5]==[19078,1836962,20534493,10220331],"totals")
    t = read_numbers((V/"triggercheck.txt").read_text())
    r = read_numbers((V/"sahicheck.txt").read_text())
    need([x[3:] for x in r[1:]]==[t[i][2:]for i in (0,2,6)],"singleton groups")
    print("Local files, two sets of five-bit counts, and overlapping box counts agree.")
    return a


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packed", action="store_true", help="Full packed integer check with python-flint")
    p.add_argument("--c", action="store_true", help="Build and execute all three C programs")
    p.add_argument("--cc", default=os.getenv("CC","clang"))
    p.add_argument("--lean-bundled", action="store_true", help="Use Clang bundled with Lean on Windows")
    p.add_argument("--lean", action="store_true", help="Rebuild and replay just the digit lemma")
    args=p.parse_args()
    expected=check()
    if args.packed:
        result=subprocess.check_output([sys.executable,"-B",str(C/"packed5.py")],cwd=C,text=True)
        print(result)
        need(packed(result)==expected,"packed rerun")
    with tempfile.TemporaryDirectory(dir=ROOT) as td:
        d=Path(td)
        if args.c:
            for target,log in (("fair5","fair5out"), ("triggercheck","triggercheck"), ("sahicheck","sahicheck")):
                extra=["-DLEAN_BUNDLED","-fuse-ld=lld"] if args.lean_bundled else []
                prog=d/(target+(".exe" if os.name=="nt" else ""))
                subprocess.run([args.cc,"-std=c99","-O3",*extra,str(C/(target+".c")),"-o",str(prog)],check=True)
                data=(subprocess.check_output([sys.executable,"-B",str(C/"fairgen.py")])
                      if target=="fair5" else None)
                txt=subprocess.check_output([str(prog)],cwd=d,input=data).decode("ascii")
                need(read_numbers(txt)==read_numbers((V/(log+".txt")).read_text()),target)
                print(target, "PASS", flush=True)
        if args.lean:
            with zipfile.ZipFile(ROOT.parent/"lean-sources.zip") as archive:
                (d/"SahiDigits.lean").write_bytes(archive.read("lean/SahiDigits.lean"))
            (d/"lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="ascii")
            env=dict(os.environ, LEAN_PATH=str(d))
            subprocess.run(["lean","-o","SahiDigits.olean","SahiDigits.lean"],cwd=d,check=True,env=env)
            a=subprocess.check_output(["lean","--stdin"],input=b"import SahiDigits\n#print axioms SahiDigits.valid\n",cwd=d,env=env)
            print(a.decode("utf-8"))
            need(b"sorryAx" not in a and b"Quot.sound" in a, "axioms")
            subprocess.run(["leanchecker","-v","SahiDigits"],cwd=d,env=env,check=True)


if __name__=="__main__":
    main()
