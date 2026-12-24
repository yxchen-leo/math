"""Repack output, discarding timings and search scores. No role in verification."""
import sys,gzip
from audit import records
from pathlib import Path

def main(src,dst):
    with gzip.GzipFile(str(dst),'wb',compresslevel=9,mtime=0) as out:
        header=False
        for U,r,a,H,J,bans in records(src):
            if not header:
                out.write(f'# U={U} row=Rmod2U,phase,H,J,two-placeholders,prime:residue*\n'.encode())
                header=True
                base=U
            if U!=base:
                raise ValueError(U)
            out.write((' '.join([str(x) for x in (r,a,H,J,'-','-')]+[f'{q}:{v}' for q,v in sorted(bans)])+'\n').encode('ascii'))
if __name__=='__main__':
    main(Path(sys.argv[1]),Path(sys.argv[2]))

