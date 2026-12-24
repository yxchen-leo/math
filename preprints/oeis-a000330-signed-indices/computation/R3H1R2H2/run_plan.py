"""A plain list of finite search blocks, with one worker and a stop on any hit."""
from scan import *
if __name__=='__main__':
    assert __debug__
    for arg in sys.argv[1:]:
        for line in (D/arg).read_text(encoding='utf8').splitlines():
            if not line.strip() or line.lstrip().startswith('#'):continue
            kind,*row=line.split()
            assert kind in ('small','large')
            if search(row,kind=='large'):sys.exit(0)
