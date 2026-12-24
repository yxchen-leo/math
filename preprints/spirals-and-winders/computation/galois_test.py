"""Evaluate the marked subgroup criterion on a *given* finite Galois action.

The input is a permutation action on a list of roots, with complex conjugation
specified in the same numbering. No floating-point recognition is used.
The Galois group and identification of the roots are mathematical inputs.
"""
import argparse
import json
from itertools import permutations
from pathlib import Path


def identity(n):
    return tuple(range(n))


def compose(a, b):
    """First b, then a."""
    return tuple(a[i] for i in b)


def inverse(a):
    out = [0] * len(a)
    for i, j in enumerate(a):
        out[j] = i
    return tuple(out)


def commutator(a, b):
    return compose(compose(a, b), compose(inverse(a), inverse(b)))


def group(gens, e, limit):
    """Closure by repeated left multiplication in a finite group."""
    active = [e]
    seen = {e}
    for h in active:
        for s in gens:
            p = compose(s, h)
            if p in seen:
                continue
            if len(seen) >= limit:
                raise ValueError("Group exceeds the enumeration limit. Use --limit to increase it.")
            seen.add(p)
            active.append(p)
    return seen


def update(H, generators, c, e, limit):
    # [ag,s][a,s]^-1 = a[g,s]a^-1. Thus [g,s] for g in H and s in
    # generators generate a normal subgroup, with abelian quotient.
    newgens = [c] if c != e else []
    result = group(newgens, e, limit)
    for g in sorted(H):
        for s in generators:
            h = commutator(g, s)
            if h not in result:
                newgens.append(h)
                result = group(newgens, e, limit)
                if len(result) == len(H):
                    return result, newgens
    return result, newgens


def parse(data):
    c = tuple(data["conjugation"])
    if not c:
        raise ValueError("A nonempty list of roots is required.")
    n = len(c)
    e = identity(n)
    gens = [tuple(g) for g in data["generators"]]
    for g in [c] + gens:
        if any(type(k) is not int for k in g) or tuple(sorted(g)) != e:
            raise ValueError(f"Expected a permutation of {e}, got {g}.")
    if compose(c, c) != e:
        raise ValueError("Conjugation must have square equal to the identity.")
    return e, tuple(dict.fromkeys(gens)), c


def criterion(data, limit=50000, crosscheck=False):
    e, gens, c = parse(data)
    H = group(gens, e, limit)
    if c not in H:
        raise ValueError("The supplied group does not contain conjugation.")
    rows = []
    while True:
        fixed = [i for i in e if all(g[i] == i for g in H)]
        rows.append({"order": len(H), "fixed": fixed})
        A, newgens = update(H, gens, c, e, limit)
        if not (c in A and A <= H):
            raise AssertionError("Not a descending chain.")
        if crosscheck:
            # For small groups only. Enumerate all pairs independently.
            allpairs = {commutator(g, h) for g in H for h in H}
            if group(allpairs | {c}, e, limit) != A:
                raise AssertionError("Disagreement with the full commutator set.")
        if H == A:
            break
        H, gens = A, newgens
    return {
        "real_indices": [i for i in e if c[i] == i],
        "levels": rows,
        "in_P": fixed,
        "real_outside_P": [i for i in e if c[i] == i and i not in fixed],
    }


def flip(n, i, j):
    r = list(range(n))
    r[i], r[j] = r[j], r[i]
    return tuple(r)


def examples():
    # The first two examples have the same abstract Galois group.
    s3 = [flip(3, 0, 1), flip(3, 1, 2)]
    wreath = [flip(6, 0, 1), flip(6, 1, 2), (3, 4, 5, 0, 1, 2)]
    return [
        ("X^3 - 2", s3, flip(3, 1, 2), [6], []),
        ("X^3 - 4*X + 1", s3, identity(3), [6, 3, 1], [0, 1, 2]),
        ("(X^3 - 3*X - 1)^2 - 3", wreath, flip(6, 4, 5),
         [72, 36, 18, 6], [0, 1, 2]),
    ]


def demo(limit):
    out = []
    for name, gens, c, orders, expected in examples():
        data = {"generators": gens, "conjugation": c}
        result = criterion(data, limit, True)
        if [x["order"] for x in result["levels"]] != orders or result["in_P"] != expected:
            raise AssertionError(name)
        out.append(dict(polynomial=name, **data, **result))
    return out


def self_test():
    # Every 2-generator action in S4, with every involution in the group.
    count = 0
    e = identity(4)
    syms = list(permutations(e))
    for i, g in enumerate(syms):
        for h in syms[i:]:
            for c in group((g, h), e, 24):
                if compose(c, c) == e:
                    criterion({"generators": [g, h], "conjugation": c}, 24, True)
                    count += 1
    return {"actions_checked": count, "examples_checked": len(demo(72))}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", nargs="?", type=Path, help="JSON; omit to run three examples")
    p.add_argument("--limit", type=int, default=50000, help="maximum group order to enumerate")
    p.add_argument("--self-test", action="store_true")
    args = p.parse_args()
    if args.limit < 1:
        p.error("--limit must be positive")
    if args.self_test:
        output = self_test()
    elif args.file:
        output = criterion(json.loads(args.file.read_text(encoding="utf8")), args.limit)
    else:
        output = demo(args.limit)
    print(json.dumps(output, indent=2))
