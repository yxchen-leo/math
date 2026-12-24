"""Check every one-word deletion by explicitly building the prefix code.

Words are processed in order of length. At each step one may use any word
of the required composition with no previously assigned prefix. The paper
proves that success is independent of these choices.
"""
from collections import Counter
from math import comb
from check import algebra

if not __debug__:
    raise RuntimeError("Run Python without -O")


def type_of(w):
    return w.count("a"), w.count("b")


def prefix_realization(words):
    leaves = set()

    def available(w, i, j):
        if w in leaves:
            return None
        if i == 0 and j == 0:
            return w
        if i:
            f = available(w + "a", i-1, j)
            if f is not None:
                return f
        if j:
            return available(w + "b", i, j-1)
        return None

    match = {}
    for w in sorted(words, key=lambda x: (len(x), x)):
        chosen = available("", *type_of(w))
        if chosen is None:
            return None
        leaves.add(chosen)
        match[w] = chosen
    assert len(leaves) == len(match) == len(words)
    assert set(match) == words
    assert all(type_of(w) == type_of(match[w]) for w in words)
    assert all(w[:j] not in leaves for w in leaves for j in range(len(w)))
    return match


def main():
    P, Q, C = algebra()
    positive = Counter()
    for w, i in P.items():
        for v, j in Q.items():
            if j > 0:
                positive[type_of(w+v)] += i*j
    negatives = Counter(type_of(w+"babb") for w in P)
    assert len(negatives) == 17 and set(negatives.values()) == {1}
    assert {c for c in negatives if positive[c] == 0} == {(10, 4)}
    T = Counter(type_of(w) for w in P)
    assert len(T) == 17
    T = Counter()
    for w, n in (P*Q).items():
        T[type_of(w)] += n
    assert [sum(T[i,j] for i in range(10)) for j in range(4)] == [8,25,28,25]
    B = {w for w in C if w.count("a") <= 10 and w.count("b") <= 4}
    assert len(B) == 88
    assert sum(comb(14-len(w), 10-w.count("a")) for w in B) == 1002
    assert prefix_realization(B) is None
    for w in sorted(B):
        assert prefix_realization(C - {w}) is not None
    print("PASS. The 88-word subset alone needs 1002 extensions.")
    print("All 88 deletions admit explicit count-preserving prefix realizations")
    print("of the remaining 323 words. Every subcode avoiding at least one of")
    print("the 88 words therefore works by restricting such a realization.")
    print("A subcode containing all 88 still requires 1002 extensions.")


if __name__ == "__main__":
    main()
