"""Verify the separate 78-file supplement for Effective ABC.

The direct proof uses 507 modules and the effective proof uses 569.
There are 491 identical modules in both. Check each Git blob before
writing a file. Never use the comparator challenge as an input theorem.
"""
from pathlib import Path
import hashlib,json,zipfile
from extract_abc import NAME,REV
from build_abc import graph_hash,GRAPH_HASH

ROOT='OAI.NumberTheory.ABC.Effective.Main'
THEOREMS=['OAI.NumberTheory.ABC.Effective.log_radical_bound',
          'OAI.NumberTheory.ABC.Effective.explicit_abc_bound']
HERE=Path(__file__).resolve().parent
SUPP_SHA='93272c2ed0004931620b95e16b98b2adb8626722073ea99c87eb944d188f204b'
EFF_HASH='5d7f820aaf2e589f0540bfeb05af3b56eef44e8233c1d8179e0f2cac05559f9c'

def require(ok,what):
    if not ok:
        raise ValueError(what)

def supplement(old,base=None):
    archive=HERE/'effective.zip'
    require(hashlib.sha256(archive.read_bytes()).hexdigest()==SUPP_SHA,'unexpected supplement')
    require(graph_hash(old)==GRAPH_HASH,'unexpected core graph')
    with zipfile.ZipFile(archive) as z:
        raw=z.read('closure-effective.json')
        g=json.loads(raw)
        require(graph_hash(g)==EFF_HASH and g['rev']==REV,'wrong effective proof')
        oldm=old['modules']
        new=g['modules']
        common=set(oldm)&set(new)
        require(len(common)==491 and len(new)==569 and ROOT in new,'effective graph')
        require(all(oldm[k]==new[k] for k in common),'disagreement on common source')
        files={'closure-effective.json':raw}
        extra={}
        for k in sorted(set(new)-common):
            require(NAME.fullmatch(k),k)
            name='src/'+k.replace('.','/')+'.lean'
            b=z.read(name)
            gh=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
            require(gh==new[k]['sha'] and len(b)==new[k]['size'],k)
            files[name]=b
            extra[k]=b
        require(sorted(z.namelist())==sorted([*files,'LICENSE']) and z.testzip() is None,'zip members')
        require(z.read('LICENSE')==(HERE/'LICENSE').read_bytes(),'license')
    if base:
        for path,b in files.items():
            f=Path(base)/path
            f.parent.mkdir(exist_ok=True,parents=True)
            if not f.is_file() or f.read_bytes()!=b:
                f.write_bytes(b)
    return g,common,extra
