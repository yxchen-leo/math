"""Turn chain.csv into a Lean proof. Lean checks all inputs, including the bridge."""
import csv
from math import isqrt
from pathlib import Path
import sys


def bridge():
    def prime(n):
        return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))
    q = 79
    while True:
        yield q
        if 2*q >= 319489:
            break
        q = next(v for v in range(2*q, q, -1) if prime(v) and prime(2*v-1))


def lean():
    yield """import Cover
-- Generated from chain.csv. No external verifier is trusted.
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace E287
"""
    small = list(bridge())
    yield f"private theorem bridge : Cover 79 (2*{small[-1]}) := by"
    yield "  have prev : Cover 79 79 := by intro n h e; omega"
    for q in small:
        yield f"  have prev := extend prev {q} (by decide) ⟨by norm_num, by norm_num⟩"
    yield "  exact prev"
    with Path(__file__).with_name("chain.csv").open(newline="", encoding="ascii") as source:
        reader = csv.reader(source)
        if next(reader) != ["b", "k", "a_q", "a_p"]:
            raise ValueError("incorrect CSV header")
        data = [tuple(map(int, row)) for row in reader]
    previous = "bridge"
    for i in range(0, len(data), 20):
        rows = data[i:i+20]
        b, k, _, _ = rows[-1]
        name = f"block{i//20}"
        yield f"\nprivate theorem {name} : Cover 79 (2*({k}*2^{b}+1)) := by"
        yield "  have prev := " + previous
        for b, k, a, c in rows:
            yield f"  have prev := appendCert prev {b} {k} {a} {c} (by decide +kernel)"
        yield "  exact prev"
        previous = name
    yield f"""
theorem covered_to_200 (N : ℕ) (lo : 79 ≤ N) (hi : N ≤ 10^200) : Hit N :=
  {previous} N lo (lt_of_le_of_lt hi (by decide +kernel))

end E287
#print axioms E287.covered_to_200"""


if __name__ == "__main__":
    Path(sys.argv[1]).write_text("\n".join(lean())+"\n", encoding="utf-8")
