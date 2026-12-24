"""Check a completed square.c log and replay all its deferred roots.

Use --direct for independent verification with Python integers (small G).
An error, stopped computation, or missing END record means incomplete.
"""
import argparse
from math import gcd
from pathlib import Path
from hashlib import sha256


def need(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def roots(G):
    for x in range(1, G+1):
        for y in range(1, min(G, x+1)+1):
            if not (x & y & 1):
                yield x, y


def replay(x, y, G, known=None):
    # Exact cycle detection (Brent). If a path never repeats or
    # exceeds the bound, this procedure will not return.
    step = length = 0
    power = 1
    first = x, y
    while True:
        if known is not None:
            if (x, y) in known:
                return "hit", step
            if x <= 3*G and y <= 3*G:
                known.add((x, y))
        g = gcd(x, y)
        if g > G:
            return "exit", step
        x, y = y, g + (x+y)//g
        step += 1
        length += 1
        if (x, y) == first:
            return "cycle", step
        if length == power:
            first = x, y
            power *= 2
            length = 0


def fields(text, keys):
    data = {}
    for token in text:
        k, v = token.split('=')
        need(k not in data and v.isdecimal(), token)
        data[k] = int(v)
    need(set(data) == set(keys.split()), data)
    return data


def verify(file, G):
    need(0 < G <= 1000000, 'G outside square.c domain')
    expected = 0
    checks = {}
    for a in range(1, G+1):
        y = min(G, a+1)
        expected += (y//2 if a % 2 else y)
        if a % 1000 == 0:
            checks[a] = expected
    wide = set()
    last_x = last_steps = last_deep = 0
    result = None
    for line in file.read_text(encoding='utf-8-sig').splitlines():
        rec = line.split()
        need(result is None and rec, 'missing or trailing record')
        if rec[0] == 'THROUGH':
            x = int(rec[1])
            vals = fields(rec[2:], 'roots steps deep wide')
            need(x == last_x + 1000 and vals['roots'] == checks.pop(x), 'bad prefix')
            need(vals['wide'] == len(wide), 'bad deferred count')
            last_x = x
        elif rec[0] == 'WIDE':
            x, y, n = map(int, rec[1:])
            need(last_x < x <= G and 1 <= y <= min(G, x+1)
                 and not (x & y & 1) and 0 <= n <= 2000000, 'invalid deferred root')
            need((x, y) not in wide, 'duplicate deferred root')
            wide.add((x, y))
            continue
        elif rec[0] == 'END':
            result = vals = fields(rec[1:], 'G box roots hits exits steps deep large peakWide wide')
            need(vals['G'] == G and vals['roots'] == expected, 'bad full count')
            need(vals['wide'] == len(wide) and vals['hits']+vals['exits']+len(wide) == expected,
                 'count mismatch')
            need(1 <= vals['box'] <= 100000 and vals['peakWide'] <= 512, 'parameters')
        else:
            raise ArithmeticError(line)
        need(vals['steps'] >= last_steps and last_deep <= vals['deep'] <= 2000000, 'bad progress')
        last_steps, last_deep = vals['steps'], vals['deep']
    need(result and not checks, 'incomplete')
    for x, y in sorted(wide):
        print('REPLAY', x, y, *replay(x, y, G), flush=True)
    print('LOG', file.name, sha256(file.read_bytes()).hexdigest())
    print('VERIFIED COUNTS AND REPLAY', expected, 'roots', len(wide), 'replayed')
    return result


def direct(G):
    known = set()
    nr = deep = 0
    counts = {'hit': 0, 'exit': 0, 'cycle': 0}
    for x, y in roots(G):
        kind, k = replay(x, y, G, known)
        counts[kind] += 1
        nr += 1
        deep = max(deep, k)
    print('PYTHON', G, 'roots', nr, counts, 'max direct steps', deep)
    return nr


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('G', type=int)
    parser.add_argument('file', type=Path, nargs='?')
    parser.add_argument('--direct', action='store_true')
    opt = parser.parse_args()
    need(opt.file or opt.direct, 'provide a log or --direct')
    if opt.file:
        report = verify(opt.file, opt.G)
    if opt.direct:
        n = direct(opt.G)
        if opt.file:
            need(report['roots'] == n, 'Python check')
