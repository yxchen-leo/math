"""Generate the five public Lean modules from the originals in an isolated folder."""
from pathlib import Path
import re

NAMES = ['SpiralResults', 'CountResults', 'SizeResults', 'TowerResults', 'Final']


def generate(name, src):
    if name not in NAMES:
        raise ValueError(name)
    marker = 'private def LogarithmsConjecture : Prop :='
    if src.count(marker) != int(name == 'TowerResults'):
        raise ValueError('unexpected helper visibility ' + name)
    # A public Target definition refers to this definition. Its type and body
    # are also checked by CompareTowers against the original private declaration.
    src = src.replace(marker, 'def LogarithmsConjecture : Prop :=')
    k = src.index('\n', src.rindex('\nimport ') + 1)
    header = src[:k]
    for n in NAMES:
        header = header.replace('import ' + n, 'import Public' + n)
    header = re.sub('^import ', 'public import ', header, flags=re.M)
    return 'module\n' + header + '\n\n@[expose] public section\n' + src[k:]


def source(name):
    here = Path(__file__).resolve().parent
    file = (here if name == 'Final' else here/'combined') / (name + '.lean')
    return generate(name, file.read_text('utf8')).encode('utf8')


def make(where):
    where.mkdir(parents=True, exist_ok=True)
    for n in NAMES:
        dest = where / ('Public' + n + '.lean')
        with dest.open('xb') as f:
            f.write(source(n))


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory', type=Path)
    make(cli.parse_args().directory)
