"""Rebuild and test the finite comparisons for dimension three in DimensionThree.md."""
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
        "three_lower": ["cost=36471284042 scale=100000000000",
                        "cost=28124030228 scale=100000000000"],
        "split_clocks": ["Verified 1796163 positive step weights on 400000 configurations."],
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
            if not all(line in output for line in expected_line):
                raise RuntimeError("Unexpected output from " + source)
    q = F(11, 4)
    x = (q-1)/(q+1)
    log_lower = 2*sum(x**(2*j+1)/(2*j+1) for j in range(17))
    u2, u3 = F(10**11, 36471284042), F(10**11, 28124030228)
    surplus = (u2+u3)*log_lower-F(1273, 200)
    if surplus <= F(56, 10000):
        raise RuntimeError("Insufficient margin")
    print("Lower bound on the margin", surplus)
    print("Dimension 3 integer comparisons passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--lean-bundled", action="store_true")
    args = parser.parse_args()
    verify(args.cc, args.lean_bundled)
