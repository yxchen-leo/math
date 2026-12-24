"""Order 67, local lower bounds on k when h=10."""
from verify67eleven import startup,stage,order,cuts,bad
def main():
    if not __debug__:raise RuntimeError("Assertions required")
    lib,eight=startup()
    for t in (32,34,36,38,40,42):
        k=min(6,42-t)
        G=[];count=0
        for g in order(10,t,k):
            count+=1
            if cuts(g) and bad(g):G.append(g)
        print("graphs",t,count,len(G),flush=True)
        stage(10,t,G,k,0,lib,eight)
if __name__=='__main__':main()
