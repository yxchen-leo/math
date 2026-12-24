"""Finite consistency checks for MO 460013. Floating-point, not used in the proof."""
from itertools import product
import numpy as np
from math import pi, log, sqrt
def kernel(N):
    i=np.arange(N,dtype=float)
    return 1/(N*np.sin(pi/N*(i[:,None]-i[None,:]+.5)))
def couplings(N):
    i=np.arange(N,dtype=float)
    d=(i[:,None]-i[None,:])%N
    s=np.sin(pi*d/N)+np.eye(N)
    J=-np.log1p(-(np.sin(pi/(2*N))/s)**2)/4
    np.fill_diagonal(J,0)
    return J
def edge_expansion(J):
    N=len(J)
    coeff=np.zeros(1<<N)
    coeff[0]=1.0
    masks=np.arange(1<<N)
    for i in range(N):
        for j in range(i):
            coeff+=np.tanh(J[i,j])*coeff[masks^(1<<i)^(1<<j)]
    return coeff*(2**N/coeff.sum())
def test(N):
    Q=kernel(N);J=couplings(N)
    Z=edge_expansion(J)
    assert np.linalg.norm(Q@Q.T-np.eye(N))<1e-11
    er=0.0;flip=0.0;logs=0.0;peak=0.0
    toggles=(2**np.arange(N))[:,None]^(2**np.arange(N))[None,:]
    off=np.triu_indices(N,1)
    for mask in range(1<<N):
        signs=1-2*((mask>>np.arange(N))&1)
        A=Q+np.diag(signs)
        d=np.linalg.det(A)
        er=max(er,abs(Z[mask]-d)/(1+abs(d)))
        if mask.bit_count()%2:continue
        assert d>0
        logs+=log(d)
        inv=np.linalg.inv(A)@np.diag(signs)
        ratios=Z[toggles^mask]/Z[mask]
        flip=max(flip,np.max(abs(ratios[off]-4*inv[off]**2)/(1+ratios[off])))
        assert np.all(ratios[off]>=np.tanh(J[off])*(1-1e-10))
        assert np.all(ratios[off]*np.tanh(J[off])<=1+1e-10)
        peak=max(peak,np.max(abs(inv)))
    assert peak<=sqrt(2)*N and max(er,flip)<1e-10
    F=-logs/2**(N+1)
    print(f"{N:2}  {F:.12f} {F/N:.12f} {er:.2e} {flip:.2e} {peak:.5f}")
    if N==6:assert abs(F-0.104798292279185297)<1e-12
def low_rank(u,v):
    N=u+v
    A=kernel(N)
    A[:u,:u]-=kernel(u)
    A[u:,u:]-=kernel(v)
    s=np.linalg.svd(A,compute_uv=False)
    return int(np.sum(s>N**-3))
def verify_displacement(u,v):
    N=u+v
    A=kernel(N)
    B=np.zeros_like(A)
    B[:u,:u]=kernel(u)
    B[u:,u:]=kernel(v)
    H=A-B
    defect=A@H+H@B
    assert np.linalg.norm(defect-(A@A-B@B))<1e-10
    assert np.linalg.matrix_rank(defect,tol=1e-10)==2
    I=np.eye(N)
    L=np.ceil(np.log2(N)).astype(int)
    for level in range(L+1):
        for sign in [-1,1]:
            z=2.**(-level)+1j*sign
            P=np.linalg.solve(A+z.conjugate()*I,A-z*I)
            T=np.linalg.solve(B+z*I,B-z.conjugate()*I)
            err=(H-P@H@T)-(2*z.real*np.linalg.solve(A+z.conjugate()*I,defect)@np.linalg.inv(B+z*I))
            assert np.linalg.norm(err)<1e-9
    print("rank-two displacement and all single-shift identities passed",u,v)
if __name__=="__main__":
    print(" N  F_printed       F_printed/N    det_err  flip_err peak_entry")
    for N in range(2,15,2):test(N)
    for u,v in [(2,2),(2,10),(10,8),(12,20),(28,36)]:verify_displacement(u,v)
    print("u v number of singular values above (u+v)^(-3)")
    for N in [16,32,64,128,256,512]:
        for u in (N//2,2,N//4):
            print(u,N-u,low_rank(u,N-u))
