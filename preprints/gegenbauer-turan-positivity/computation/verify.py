"""Check the mathematical proof in all degrees with Python's standard library."""
import json
from pathlib import Path
import sys
from time import monotonic

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parent / 'code'))
from infinite import bulk, strips
from finite import finite


def verify():
    a = bulk()
    print('Verified the four bulk regions.', a, flush=True)
    b = strips()
    print('Verified both infinite edge strips.', b, flush=True)
    c = finite(63)
    print('Verified the finite initial segment.', c, flush=True)
    return dict(bulk=a, edges=b, degrees_1_to_63=c, result='PASS')


if __name__ == '__main__':
    start = monotonic()
    result = verify()
    print(json.dumps(result, sort_keys=True))
    print('Elapsed seconds', round(monotonic()-start,2))
