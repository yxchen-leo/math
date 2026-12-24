#!/usr/bin/env python3
"""Generate the application using decreasing gap vectors and one square family."""
from pathlib import Path
import argparse
import cubic_app

ROOTS=['E137Proof.Pairs.'+s for s in ['gap_drop','bounded','count','slack','low','three_product','high']]+[
    'E137Proof.Square64.square_list','E137Proof.Square64.of_list','E137Proof.Square64.strong',
    'E137Proof.Pairs.many_of_input','E137Proof.Pairs.many','E137Proof.Pairs.solution','OMA.solution']

def make(formal=True):
    return cubic_app.make(formal,ROOTS)

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('output',type=Path)
    p.add_argument('--standalone',action='store_true')
    a=p.parse_args()
    data=make(not a.standalone).encode()
    a.output.write_bytes(data)
    print(len(data),'bytes')
