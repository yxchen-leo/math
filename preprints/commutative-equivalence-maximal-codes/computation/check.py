"""Cross-check the polynomial construction, two recorded expansions and the Lean witnesses.

Collection edition. The two expansions are those in public note 3058202.
The original file check is adapted to the companion source archive.

Python 3.10 or later, standard library only. No writes or network access.
The free-algebra sign checks are separate from the direct residual test.
"""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from math import comb
from pathlib import Path
from zipfile import ZipFile
import json
import re

if not __debug__:
    raise RuntimeError("Run Python without -O")

ROOT = Path(__file__).resolve().parents[1]
SLUG = "commutative-equivalence-maximal-codes"
PROOF = "lean/proofs/commutative-equivalence-maximal-codes.lean"
PROOF_HASH = "04567f77014e72782ed96482a53dd3f6f45723d3f94f4ac0eec9a07da4855cf7"


def read_json(p):
    return json.loads(p.read_bytes())


class Poly(dict):
    """Integral polynomial in two noncommuting letters, epsilon = empty string."""

    def __init__(self, coeff):
        super().__init__({w: n for w, n in coeff.items() if n})

    def __add__(self, other):
        return Poly({w: self.get(w, 0) + other.get(w, 0)
                     for w in self.keys() | other.keys()})

    def __neg__(self):
        return Poly({w: -n for w, n in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        terms = Counter()
        for u, i in self.items():
            for v, j in other.items():
                terms[u + v] += i * j
        return Poly(terms)

    def __pow__(self, exponent):
        assert type(exponent) is int and exponent >= 0
        result = Poly({"": 1})
        for _ in range(exponent):
            result = result * self
        return result

    def __le__(self, other):
        return all(n > 0 for n in (other - self).values())


def algebra():
    e, a, b = (Poly({w: 1}) for w in ("", "a", "b"))
    zero = Poly({})
    x, y, z = a*a, a*b, b*b
    v, D = b*a*z, (y+z)*a
    F, R, L = e + y*v, e + x, e + y + y*x**4
    S = e + x**2 * F
    G = (e + x**2)*F + x*v
    Q = (e+b)*(e+a)*G - v
    E = L*R*D - y*y*a - y*x**4*z*a + y*a*z*a
    P = L*R + E
    H = e-a-b
    M, V, W = G + (a+b)*v, x*G + v, x**4*F + x**3*v + v

    # Identities and each of the four nonnegative remainders in the paper.
    assert H*(e+b)*(e+a) == e-x-y-z-D
    assert (a+b)*v == D*z
    assert H*Q == (e-D)*M - V - (y+z)*S
    assert R*M + W == R*V + R*D*z + F
    assert L*R*D*z + L*F == E*z + y*a*v + y*x**4*b*v + e + y + y*v + y*x**4*F
    assert zero <= E <= P*D
    assert y*a <= E
    assert y*a*v + y*x**4*b*v <= E*V
    assert E*z+y <= P*(y+z)*S
    assert y*v+y*x**4*F <= L*W
    A = (P*D-E)*M
    B = E*V-y*a*v-y*x**4*b*v
    J = P*(y+z)*S-E*z-y
    K = L*W-y*v-y*x**4*F
    assert all(zero <= part for part in (A, B, J, K))
    C = e-P*H*Q
    assert C == A+B+J+K
    assert "" not in C and set(C.values()) == {1}
    assert sum(P.values()) == 17 and sum(Q.values()) == 19
    assert len(C) == 324 and max(map(len, C)) == 28
    assert sum(Fraction(1, 2**len(w)) for w in C) == 1

    # In the abelianization the only contribution to (10,4) has sign -1.
    pairs = [(p, q, i*j) for p, i in P.items() for q, j in Q.items()
             if ((p+q).count("a"), (p+q).count("b")) == (10, 4)]
    assert pairs == [("ab" + "a"*8, "babb", -1)]
    pq = Counter()
    for w, c in (P*Q).items():
        pq[w.count("a"), w.count("b")] += c
    assert {t: c for t, c in pq.items() if c < 0} == {(10, 4): -1}
    return P, Q, set(C)


def board_poly(line):
    return Poly({"": 1}) + sum((Poly({w.lstrip("-"): -1 if w.startswith("-") else 1})
                                for w in line.split()), Poly({}))


def extract_tries():
    # Reconstruct the finite languages directly from the 91 shared nodes.
    with ZipFile(ROOT / "lean-sources.zip") as archive:
        proof = archive.read(PROOF)
    assert sha256(proof).hexdigest() == PROOF_HASH
    data = proof.decode("utf-8")
    assert data.count("def t0 : Trie := .leaf\n") == 1
    table = {0: frozenset()}
    for n, is_word, left, right in re.findall(
            r"^def t(\d+) : Trie := \.node (true|false) t(\d+) t(\d+)$", data, re.M):
        assert int(n) == len(table)
        words = {""} if is_word == "true" else set()
        words.update("a"+w for w in table[int(left)])
        words.update("b"+w for w in table[int(right)])
        table[int(n)] = frozenset(words)
    assert len(table) == 92

    def language(name):
        ref, = re.findall(r"^def " + name + r" := t(\d+)$", data, re.M)
        return table[int(ref)]

    return language("codeTree"), language("remTree")


def residuals(C):
    # Independent least fixed point by all comparable pairs.
    R = {y[len(x):] for x in C for y in C if x != y and y.startswith(x)}
    assert len(R) == 343
    queue = list(R)
    while queue:
        r = queue.pop()
        assert r and r not in C
        for w in C:
            v = None
            if w.startswith(r):
                v = w[len(r):]
            elif r.startswith(w):
                v = r[len(w):]
            if v is not None and v not in R:
                R.add(v)
                queue.append(v)
    assert len(R) == 586 and R.isdisjoint(C) and "" not in R
    return R


def main():
    P, Q, C = algebra()
    encoded = read_json(ROOT / "computation" / "code324.json")
    assert encoded["P"] == P and encoded["Q"] == Q and encoded["C"] == sorted(C)
    assert (encoded["u"], encoded["v"]) == (10, 4)
    note = (ROOT / "computation" / "polynomials.txt").read_bytes()
    for key, poly in [("P", P), ("Q", Q)]:
        line, = re.findall("^" + key + ": (.*)$", note.decode().strip().replace("\r", ""), re.M)
        assert board_poly(line) == poly
    R = residuals(C)
    assert extract_tries() == (C, R)
    score = sum(comb(14-len(w), 10-w.count("a")) for w in C
                if w.count("a") <= 10 and w.count("b") <= 4)
    assert score == 1002 > comb(14, 10) == 1001
    print("PASS. Integral identities and all coefficientwise inequalities.")
    print("PASS. The recorded expansions, word list and Lean tries encode the same data.")
    print("324 words, maximum length 28, Kraft mass 1, residuals 343 -> 586.")
    print("Score 1002 > 1001. Only negative coefficient of abelian PQ is -1 at (10,4).")
    print("Checked the Lean witness file digest and tries. The check does not execute Lean.")


if __name__ == "__main__":
    main()
