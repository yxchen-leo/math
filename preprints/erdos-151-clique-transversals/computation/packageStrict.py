"""Build an offline verifier for the strict estimate. Python 3.10+."""
import hashlib,zipfile
from pathlib import Path
def sha(b):return hashlib.sha256(b).hexdigest()
def package():
    root=Path(__file__).resolve().parent
    paths=['严格邻域不等式.md','verifyEquality.py','equality-check.txt','links.py','losscheck.py','三重边界.md','H13证明.md','九度可分性.md','verify9.py','verify9.txt','packageStrict.py']
    D={a:(root/a).read_bytes() for a in paths}
    lines=D[paths[2]].decode('utf8').splitlines()
    doc=D[paths[0]].decode('utf8')
    assert 'pass 249 182099 64 7' in lines and 'pass 7 16165 3 3' in lines
    assert lines[-1]=='strict local inequality checked'
    for row in lines:
        if row.startswith('last '):
            assert row[6:row.index(')')] in doc
    for value in D.values():
        assert b'X-'+b'Attempt:' not in value and b'Us'+b'ers\\' not in value
    D['SHA256SUMS.txt']=''.join(sha(D[a])+'  '+a+'\n' for a in sorted(D)).encode()
    p=root/'Erdos151Strict-paper.zip'
    with zipfile.ZipFile(p,'w')as Z:
        for a in sorted(D):
            Z.writestr(zipfile.ZipInfo(a,(2026,12,13,0,0,0)),D[a],zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(p)as Z:
        assert Z.testzip() is None
        assert all(Z.read(a)==d for a,d in D.items())
    print(p.name,len(D),p.stat().st_size,sha(p.read_bytes()))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    package()
