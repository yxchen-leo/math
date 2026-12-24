"""Linear optimization on arbitrary complex trivalent rank-two trees, rational input.

A profile stores the score A for a (2,2) boundary and the numbers
r(L) = A - D(L), where D is the best score against a pure test whose
kernel is L.  All but finitely many lines have the same value.  A
negative default signals a unique preferred line of the output.
The formulas here use only two-dimensional linear maps on each edge.
"""
from dataclasses import dataclass
from pathlib import Path
import argparse
import json
import rectangular_dp as r
import tree_loss as tl

E0,E1=r.basis


def mv(G,x):
    return r.primitive((r.dot(G[0],x),r.dot(G[1],x)))


@dataclass
class Profile:
    active: int
    default: int
    exceptions: dict

    def __post_init__(self):
        self.exceptions={x:u for x,u in self.exceptions.items() if u!=self.default}
        if self.default<0:
            if len(self.exceptions)!=1 or min(self.exceptions.values()) < -self.default:
                raise ArithmeticError("invalid preferred interval")
        if min(self.active,self.active-self.default)<0 or any(
                u<0 or u>self.active for u in self.exceptions.values()):
            raise ArithmeticError("invalid radii")

    def rad(self,x):
        return self.exceptions.get(x,self.default)

    def test(self,x):
        return self.active-self.rad(x)

    @property
    def preferred(self):
        return next(iter(self.exceptions)) if self.default<0 else None

    @property
    def delta(self):
        return max(0,-self.default)

    @property
    def score(self):
        return self.active+self.delta

    def transport(self,G):
        if not r.det(*G):
            raise ValueError("singular transport")
        return Profile(self.active,self.default,{mv(G,x):d for x,d in self.exceptions.items()})

    def edge(self,c):
        if c<0:
            raise ValueError("negative score")
        return Profile(self.active+c,self.default+c,{x:d+c for x,d in self.exceptions.items()})

    def data(self):
        return dict(linear_score=self.score,active=self.active,default=self.default,
                    preferred=self.preferred,exceptions=[(k,d) for k,d in sorted(self.exceptions.items())])


def merge(is_W,L,R,branches=None):
    """Combine the two profiles before assigning the score of the parent edge."""
    def record(tag):
        if branches is not None:
            branches[tag]=branches.get(tag,0)+1
    A=L.active+R.active
    def regular(P):
        x=P.preferred
        return x is not None and x[0] and (is_W or x[1])
    if regular(L) or regular(R):
        if not regular(L) or (regular(R) and R.delta>L.delta):
            L,R=R,L
        record(("W" if is_W else "G")+"-regular-"+(
            "neutral" if not R.delta else ("regular" if regular(R) else "singular")))
        x,y=L.preferred
        F=((y,x),(x,0)) if is_W else ((x,0),(0,y))
        pushed=R.transport(F)
        a=L.delta
        default=min(a,pushed.default)
        bad=(E0,) if is_W else (E0,E1)
        exc={z:min(a,v) for z,v in pushed.exceptions.items()}
        for z in bad:
            exc[z]=pushed.rad(z)
        return Profile(A+a,default,exc)
    if is_W:
        u,v=L.rad(E1),R.rad(E1)
        if u>v:
            L,R,u,v=R,L,v,u
        delta=max(u,R.delta)
        record("W-both-singular-"+("gap" if R.delta>u else ("point" if not delta else "overlap")))
        return Profile(A-u,-delta,{E0:v})
    low=-(L.rad(E1)+R.rad(E1))
    high=L.rad(E0)+R.rad(E0)
    if low>high:
        raise ArithmeticError("empty signed interval")
    record("G-axes-"+("positive" if low>0 else ("negative" if high<0 else "zero")))
    return Profile(A,-max(0,low,-high),{E0:high,E1:-low})


def solve(g,W,pairs,branches=None,observe=None,top=None):
    root,default_top=r.tree_data(g,W)
    if top is None:
        top=default_top
    if top>=0 or top not in g or len(g[top])!=1:
        raise ValueError("a physical root leaf is required")
    root=next(iter(g[top]))
    def visit(v,p):
        if v<0:
            P=Profile(0,0,{})
        else:
            a,b=[visit(w,v) for w in g[v] if w!=p]
            P=merge(v in W,a,b,branches)
        P=P.transport(r.pairing(pairs,p,v)).edge(g[v][p])
        if observe is not None:
            observe(v,p,P)
        return P
    return visit(root,top)


def optimum(g,W,pairs):
    """Recover an attaining set using the low bits of one perturbed optimum."""
    es=sorted((i,j) for i in g for j in g[i] if i<j)
    scale=1<<len(es)
    perturbed={v:{} for v in g}
    for k,(a,b) in enumerate(es):
        perturbed[a][b]=perturbed[b][a]=g[a][b]*scale+(1<<k)
    val,bits=divmod(solve(perturbed,W,pairs).score,scale)
    used=tuple(e for k,e in enumerate(es) if (bits>>k)&1)
    if val!=sum(g[i][j] for i,j in used):
        raise ArithmeticError("low-bit recovery failed")
    return val,used


def data(obj):
    from signed_tree import inside
    g,_,_=tl.graph(obj)
    W=obj["W"]
    if (not isinstance(W,list) or any(type(x)!=int for x in W)
            or len(W)!=len(set(W)) or not set(W)<=set(v for v in g if v>=0)):
        raise ValueError("invalid W label")
    pairs={}
    for i,j,M in obj.get("pairings",[]):
        if (i,j) in pairs or (i,j) not in inside(g):
            raise ValueError("duplicate, reversed, or absent edge")
        if len(M)!=2 or any(len(row)!=2 or any(type(x)!=int for x in row) for row in M):
            raise ValueError("2 by 2 integer pairing required")
        pairs[i,j]=tuple(map(tuple,M))
        if not r.det(*pairs[i,j]):
            raise ValueError("singular pairing")
    return g,W,pairs


def analyze(obj,cross_check=False):
    g,W,pairs=data(obj)
    counts={}
    ans=solve(g,W,pairs,counts).data()
    ans["branches"]=counts
    score,chosen=optimum(g,W,pairs)
    if score!=ans["linear_score"]:
        raise ArithmeticError("perturbed score check failed")
    ans["selected_edges"]=chosen
    if cross_check:
        score,used=r.direct(g,W,pairs)
        if score!=ans["linear_score"]:
            raise ArithmeticError("independent four-copy check failed")
        hit=set(chosen)
        mask={i:{j:int(r.edge(i,j) in hit) for j in g[i]} for i in g}
        if r.direct(mask,W,pairs)[0]!=len(chosen):
            raise ArithmeticError("recovered set is not feasible")
        ans["four_copy_witness"]=used
    return ans


def main():
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("file",type=Path)
    cmd.add_argument("--cross-check",action="store_true")
    args=cmd.parse_args()
    try:
        print(json.dumps(analyze(json.loads(args.file.read_text(encoding="utf-8-sig")),args.cross_check),indent=2))
    except (KeyError,TypeError,ValueError,OSError) as exc:
        cmd.error(str(exc))


if __name__=="__main__":
    main()
