"""Rebuild and test the finite comparisons for dimension four in FourLevels.md."""
from pathlib import Path
from fractions import Fraction as F
import argparse
import os
import subprocess
import tempfile
import shutil


def verify(cc, bundled):
    compiler = shutil.which(cc)
    if not compiler:
        raise RuntimeError(f"Compiler not found: {cc}")
    base = Path(__file__).resolve().parent
    expected = {
        "three_drift": "d=3 level rows=179334210 cost=28327148457 scale=100000000000",
        "new_four": "d=4 level rows=147115806 cost=23326996046 scale=100000000000",
        "far_clocks": "Verified 120000 strict rows,",
    }
    flags = ["-std=c99", "-Wall", "-Wextra", "-O2", "-ftrapv"]
    if bundled:
        flags += ["-DLEAN_BUNDLED", "-fuse-ld=lld"]
    with tempfile.TemporaryDirectory() as tmp:
        for source, expected_line in expected.items():
            binary = Path(tmp) / (source + (".exe" if os.name == "nt" else ""))
            subprocess.run([compiler, *flags, str(base / (source + ".c")),
                            "-o", str(binary)], cwd=tmp, check=True)
            output = subprocess.check_output([str(binary)], cwd=tmp, text=True)
            print(output.strip(), flush=True)
            if expected_line not in output:
                raise RuntimeError("Unexpected output from " + source)
    q = F(71, 20)
    x = (q-1)/(q+1)
    log_lower = 2*sum(x**(2*j+1)/(2*j+1) for j in range(17))
    u3, u4 = F(10**11, 28327148457), F(10**11, 23326996046)
    surplus = (u3+u4)*log_lower-F(1236, 125)
    if surplus <= F(158, 10000):
        raise RuntimeError("Insufficient margin")
    print("Lower bound on the margin", surplus)
    print("Dimension 4 integer comparisons passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--lean-bundled", action="store_true")
    args = parser.parse_args()
    verify(args.cc, args.lean_bundled)
