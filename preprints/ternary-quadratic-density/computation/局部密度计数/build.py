"""Compile the local appendix using the companion manuscript's build driver."""
from pathlib import Path
import argparse
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent / 'ternary-quadratic-density' / 'scripts'))
import build_paper


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    build_paper.arguments(parser)
    parser.add_argument('--out', type=Path, default=ROOT / 'build' / 'DyadicValueSets.pdf')
    options = parser.parse_args()
    build_paper.build(ROOT / 'appendix', options.out.resolve(), options.engine, options.cached)
