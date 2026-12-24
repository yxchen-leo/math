"""Numerical checks of the asymptotic formula, independent of the proof.
python check.py 32 128 512 2048 8192
Python 3.10+, NumPy and SciPy. The root proof in Proof.md is analytic.
"""
import sys
from math import log,pi
import numpy as np
from scipy.special import ai_zeros
from scipy.linalg import toeplitz,eigvalsh
from scipy.sparse.linalg import LinearOperator,eigsh
from scipy.fft import fft,ifft

z=-ai_zeros(3)[0]
def three(R,iterative=True):
    c=np.zeros(R,dtype=complex)
    c[1:]=1j/np.arange(1,R)
    if not iterative:
        return eigvalsh(toeplitz(c),subset_by_index=(R-3,R-1))[::-1]
    a=fft(np.r_[c,0,c[:0:-1].conj()])
    def mv(v):
        return ifft(a*fft(v.ravel(),2*R))[:R]
    T=LinearOperator((R,R),matvec=mv,dtype=np.complex128)
    values,vectors=eigsh(T,k=3,which="LA",v0=np.ones(R,dtype=complex),tol=1e-12,ncv=min(48,R))
    for l,v in zip(values,vectors.T):
        if np.linalg.norm(mv(v)-l*v)>2e-10:
            raise ArithmeticError('eigenvector residual')
    return np.sort(values)[::-1]

if __name__=="__main__":
    print('R      j    R*gap        R*gap/log(R)    residual after 3 terms')
    for R in map(int,sys.argv[1:] or [32,128,512,2048,8192]):
        if R<8:raise ValueError('R must be at least 8 for this diagnostic')
        v=three(R)
        if R<=512 and not np.allclose(v,three(R,False),rtol=0,atol=2e-11):
            raise ArithmeticError('direct diagonalization')
        for j,t in enumerate(v):
            value=(pi-t)*R
            prediction=2/pi*(log(R)-log(log(R)))+4**(2/3)*z[j]*(log(R)/(2*pi))**(1/3)
            print(f'{R:7d} {j+1:2d} {value:12.7f}   {value/log(R):12.7f}   {value-prediction:10.6f}',flush=True)
