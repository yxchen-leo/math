"""Emit the two exact lattice plates in paper/contact.tex. No external graphics."""
from pathlib import Path

from evolution import corner_layers, wedge_layers, prefix, copy


def picture(h):
    N=2*h
    r=prefix(h)
    C=list(corner_layers(r+2,r+1))
    A=list(wedge_layers(N+r+1))
    left=copy(h,True,C[-1])
    right=copy(h,False,C[-1])
    possible=left|right
    actual=A[-1]
    assert actual <= possible
    holes=possible-actual
    shared=left&right
    marked=holes|shared
    assert (len(shared),len(holes))==((2,0) if h==8 else (3,9))
    past=set().union(*A[N-1:-1])
    lo=min(x for e in possible | past for x,_ in e)
    hi=max(x for e in possible | past for x,_ in e)
    size=hi-lo+2
    def pt(p):
        return '('+','.join(str(x-lo+1) for x in p)+')'
    yield r'\begingroup\setlength{\unitlength}{'+f'{190/size:.3f}'+r'pt}'
    yield r'\begin{picture}('+f'{size},{size})'
    for i in range(5*size+1):
        a=i/5
        yield r'\put('+f'{a:.1f},{a:.1f}'+r'){\color{faint}\circle*{0.09}}'
    for color,thick,edges in [
        ('faint','0.82',past),('east','1.35',right-marked),('west','1.35',left-marked),
        ('contact','1.85',marked)]:
        yield r'\color{'+color+r'}\linethickness{'+thick+r'pt}'
        for p,q in sorted(edges):
            dx,dy=q[0]-p[0],q[1]-p[1]
            yield r'\put'+pt(p)+r'{\line('+f'{dx},{dy}'+r'){1}}'
    if holes:
        # Contacts lying on the axis, each with a double arrival.
        tips=[(25,25),(27,27),(28,28)]
        for p in tips:
            yield r'\put'+pt(p)+r'{\circle*{0.64}}'
    yield r'\end{picture}\endgroup'


def figure():
    for h in (8,16):
        yield r'\begin{minipage}[t]{0.485\linewidth}\centering'
        yield from picture(h)
        yield r'\par\smallskip\small'
        if h==8:
            yield r'$N=16$, offset 7. Two pairs coincide.'
        else:
            yield r'$N=32$, offset 13. Three tips are lost.'
        yield r'\end{minipage}'+(r'\hfill' if h==8 else '')
    yield r'''\caption{First contact. The old front and the growth through the last
agreeing layer are gray. The next proposals from the separate corners
are teal and orange. In the left panel the two magenta edges survive
once each. In the right panel the magenta edges are suppressed.
The three that lie on the axis were counted from both sides.}
\label{fig:contact}
\end{figure}'''


if __name__=='__main__':
    dst=Path(__file__).resolve().parents[1]/'paper'/'contact.tex'
    dst.write_bytes(('\n'.join([r'\begin{figure}[ht]',r'\centering',*figure()])+'\n').encode('ascii'))
