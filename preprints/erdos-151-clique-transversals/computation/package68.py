"""Check the data included in the order-68 paper bundle and reproduce the zip."""
from pathlib import Path
import hashlib,zipfile,ast,collections,sys

def sha(b):
    return hashlib.sha256(b).hexdigest()

def package():
    root=Path(__file__).resolve().parent
    files=['68点复算.md','68点大邻域.md','68点九度筛选.md','68点接触.md','package68.py']
    files+=['verify68'+x+'.py' for x in ('high','rows','pay','contact','marked')]
    files+=['verify68-'+x+'.txt' for x in ('small','fast','slow','extra')]
    files+=['rows68-'+x+'.txt' for x in ('8','9','10','recheck')]
    files+=['pay68.txt','marked68.txt','contact68.txt']
    prev='Erdos151Order69-paper.zip'
    files.append(prev)
    entries={f:(root/f).read_bytes() for f in files}
    assert sha(entries[prev])=='9838f6fd24fad521f59953a46e14899d739bbc4760839316679e6c3b75b4a168'
    with zipfile.ZipFile(root/prev) as z:
        assert not z.testzip()
        for k in z.namelist():
            if k.endswith(('.md','.py')):
                assert z.read(k)==(root/k).read_bytes(),k
                entries[k]=z.read(k)
    def lines(f):
        return entries[f].decode('utf8').splitlines()
    m=collections.defaultdict(collections.Counter)
    seen=set()
    for l in lines('marked68.txt'):
        _,n,k,c=l.split(' ',3)
        assert (n,k) not in seen
        seen.add((n,k))
        m[int(k)].update(dict(ast.literal_eval(c.rsplit(' ',1)[0])))
    assert len(seen)==24 and sum(x['all'] for x in m.values())==424294
    for k,x in m.items():
        assert f"| {k} | {x['all']:,} | {x['coarse']:,} | {x['tight']:,} | 0 |" in lines('68点接触.md')
    assert b"'domination': 5" in entries['contact68.txt']
    assert lines('pay68.txt')[-2:]==['remaining links 0','verified']
    def strip_time(names):
        return sorted(l.rsplit(' ',1)[0] for name in names for l in lines('rows68-'+name+'.txt')
                      if l.startswith(('DONE ','retained ')))
    primary=strip_time(('8','9','10'))
    assert primary==strip_time(('recheck',))
    assert sum(x.startswith('DONE ') for x in primary)==6 and len(primary)==21
    sizes=[]
    for name in ('fast','slow','extra'):
        for l in lines('verify68-'+name+'.txt'):
            if not l.startswith('done '): continue
            h,t,k=map(int,l.split()[1:4])
            fields=ast.literal_eval(l.split('Counter(')[1].split(')')[0])
            assert not fields.get('left',0)
            sizes.append((h,t,k,fields['weights']))
    assert sorted(sizes)==[(9,30,6,10296),(9,32,4,495),(9,32,7,6435),
                           (10,32,6,706629),(10,34,4,39705),(10,36,2,957)]
    for k,data in entries.items():
        assert b'X-'+b'Attempt:' not in data and b'Us'+b'ers\\' not in data
        if k.endswith('.md'):assert b'{{' not in data
    entries['SHA256SUMS.txt']=''.join(sha(entries[n])+'  '+n+'\n' for n in sorted(entries)).encode()
    out=root/'Erdos151Order68-paper.zip'
    with zipfile.ZipFile(out,'w') as z:
        for k in sorted(entries):
            z.writestr(zipfile.ZipInfo(k,(2026,12,13,0,0,0)),entries[k],zipfile.ZIP_DEFLATED,compresslevel=9)
    with zipfile.ZipFile(out) as z:
        assert not z.testzip()
        assert all(z.read(k)==v for k,v in entries.items())
    print(out.name,len(entries),out.stat().st_size,sha(out.read_bytes()))

if __name__=='__main__':
    if not __debug__:sys.exit('Enable assertions.')
    package()
