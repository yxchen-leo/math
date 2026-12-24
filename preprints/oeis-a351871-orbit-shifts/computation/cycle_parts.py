"""Replay a subset of the period-14 calculation or verify complete coverage.

Use cycle_split 14 65536 15 5 64 I > DIR/sec-I.log, for I = 0..63.
Then python -B cycle_parts.py PATH_TO_cycle_split_wide DIR [I ...]
Omitting the indices verifies all 64. An optional --cache DIR stores
successful C block outputs by hash. --batch sets the block length. The Python fallback runs every time.
"""
from pathlib import Path
import argparse
from hashlib import sha256
from time import monotonic

from cycle_recheck import readlog, verify_block, need

KEY = (14, 65536, 15)
SPLIT, PIECES = 5, 64


def verify_one(exe, digest, path, index, cache, batch=100):
    start = monotonic()
    records = readlog(path, False, SPLIT, index, PIECES, KEY)
    with path.open('rb') as file:
        sha = sha256()
        for line in file:
            sha.update(line)
    end = line.decode('ascii').split()
    need(end[0] == 'end', 'final record')
    p = end.index('nodes') + 1
    nodes = tuple(map(int, end[p:p+KEY[0]]))
    need(len(nodes) == KEY[0] and nodes[0] == 1, 'node counts')
    pathnodes = nodes[:KEY[0]-SPLIT+1]
    print('part', index, 'sha256', sha.hexdigest(), 'records', len(records), 'nodes', nodes, flush=True)
    pending = 0
    need(1 <= batch <= 20000, 'batch size')
    for offset in range(0, len(records), batch):
        block = records[offset:offset+batch]
        pending += verify_block(exe, digest, block, cache)
    print('VERIFIED PART', index, 'records', len(records), 'Python', pending,
          'seconds', round(monotonic()-start, 3), flush=True)
    return pathnodes, len(records), pending


def verify(args):
    digest = sha256(args.program.read_bytes()).digest()
    if args.cache:
        args.cache.mkdir(parents=True, exist_ok=True)
    print('Replay executable', digest.hex(), flush=True)
    prefix = None
    records = pending = 0
    indices = args.parts or list(range(PIECES))
    need(len(set(indices)) == len(indices), 'duplicate shard')
    for i in indices:
        need(0 <= i < PIECES, 'invalid shard')
        nodes, n, k = verify_one(args.program.resolve(), digest, args.directory/('sec-%d.log' % i), i, args.cache, args.batch)
        if prefix is None:
            prefix = nodes
        need(prefix == nodes, 'search prefix inconsistent across parts')
        records += n
        pending += k
    if set(indices) == set(range(PIECES)):
        print('COMPLETE 64 parts, entry nodes', prefix, 'wide', records, 'Python', pending, flush=True)
    else:
        print('Partial selection', indices, 'wide', records, 'Python', pending, flush=True)


if __name__ == '__main__':
    opts = argparse.ArgumentParser()
    opts.add_argument('program', type=Path)
    opts.add_argument('directory', type=Path)
    opts.add_argument('parts', nargs='*', type=int)
    opts.add_argument('--cache', type=Path)
    opts.add_argument('--batch',type=int,default=100)
    verify(opts.parse_args())
