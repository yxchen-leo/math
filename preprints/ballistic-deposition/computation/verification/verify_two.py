"""Rebuild and test the three finite comparisons used in FourLevels.md."""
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
        "cycle14": "240 [2004784958,2004934778] / 1000000000",
        "four_levels": "d=2 level rows=13985174 cost=36752091066 scale=100000000000",
        "near_clocks": "Verified 350000 strict rows,",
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
    q = F(52, 25)
    x = (q-1)/(q+1)
    log_lower = 2*sum(x**(2*j+1)/(2*j+1) for j in range(7))
    u1, u2 = F(2004784958, 10**9), F(10**11, 36752091066)
    surplus = (u1+u2)*log_lower-F(173, 50)
    if surplus <= F(9, 10000):
        raise RuntimeError("Insufficient margin")
    print("Lower bound on the margin", surplus)
    print("Dimension 2 integer comparisons passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--lean-bundled", action="store_true")
    args = parser.parse_args()
    verify(args.cc, args.lean_bundled)
