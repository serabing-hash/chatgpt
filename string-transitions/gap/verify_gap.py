"""Verified cubic dual for the symmetric monotone string.
Run Python with numpy and python-flint. All deciding inequalities use
exact integers or outward-rounded Arb balls. The LP fit is not needed.
"""
from itertools import product
from math import comb
from pathlib import Path
from flint import arb,ctx
import numpy as np
if not __debug__: raise RuntimeError("Use Python without -O")
ctx.prec=112
v=arb("0.51228065")
T=arb("0.08961456")
S,C=T.sinh(),T.cosh()-1
lo,hi,W=map(arb,("0.07531","0.078315","2.991"))
pi=arb.pi()
d0=pi-pi/(2*v)
assert d0-lo < hi-d0
assert lo < d0 < hi < T and pi-lo < lo+W and T+25*v*(T-d0)<pi
n=[5,7,11,13,23,25]
ts=np.array([arb(1)]+[k*v for k in n],dtype=object)
fshift=np.array([arb(0)]+[k*v*d0 for k in n],dtype=object)
ctrl=Path(__file__).with_name("lambda59.txt")
U=np.array([[arb(x) for x in row.split()] for row in ctrl.read_text().splitlines()],dtype=object)
assert U.shape==(7,7) and all(0<=x<3 for x in U.flat)
degree=6
def maxabs(A):
  return np.array([max([abs(x).upper() for x in col]) for col in A.T],dtype=object)
m0=maxabs(U)
m1=maxabs(np.diff(U,axis=0))*degree/W
m2=maxabs(np.diff(U,n=2,axis=0))*degree*(degree-1)/(W*W)
ad=np.array([hi]+[k*v*(hi-d0) for k in n],dtype=object)
mx=m2@(ad+S+S*S/2+C*C/2)+2*(S+S*S)*(m1@ts)+(S+2*S*S)*(m0@(ts**2))
md=m0@((ad+S*S/2)*ts**2)
print("Hessian bounds",mx,md,flush=True)
N=4096
K=2
R=5*10**8
def fixed(x):
    a=int((x*R).floor().lower().unique_fmpz())
    assert abs(x*R-a)<2
    return a
def fixed_table(A):
    return np.array([[fixed(x) for x in row] for row in A],dtype=np.int64)
def sine(z,sg):
    return np.array([sg*z.sin()]+[(t*z-u).sin() for t,u in zip(ts[1:],fshift[1:])],dtype=object)
ell=fixed_table([np.array([arb(comb(degree,j)*i**j*(N-i)**(degree-j))/N**degree for j in range(degree+1)])@U for i in range(N+1)])
f=fixed_table([S/2*sine(lo+W*i/N,1) for i in range(N+1)])
assert np.max(np.abs(ell))<=3*R and np.max(np.abs(f))<=R//10
# Upper error for all products, per summand.
# ||lambda||_infty<3, ||a+f+f+b||_infty<.4, seven components
# with <2/R per entry. 7*(3*8+.4*2)/R <175/R.
Tminus=arb("0.08961452")
assert d0+arb("0.003003")<hi and Tminus<T
Sm,Cm=Tminus.sinh(),Tminus.cosh()-1
variation=max(sum(row).upper() for row in U)*((S-Sm)+(S*S-Sm*Sm)/2+(C*C-Cm*Cm)/2)
assert variation<arb("0.00000015")
err=arb(175)/R+variation
print("uniform T allowance",variation,"d floor",hi,"tail floor",pi/(2*(pi-hi)),"rank cutoff",T/(v*(hi-d0)),flush=True)
def check(j):
    d=lo+(hi-lo)*j/K
    b0=fixed_table([sine(d,-1)+C*C/2])[0]
    b=fixed_table([S*S/2*sine(d+W*i/N,-1) for i in range(N+1)])
    assert max(abs(b0))<=R//4 and np.max(np.abs(b))<=R//100
    t0=ell@b0
    # evaluate dot products at requested nodes directly
    def val(i,j,k):
        vec=ell[i]*(f[j]+f[k]+b[abs(k-j)])
        return t0[i]+vec.sum(axis=-1)
    def H(Z):
        i,j,k=Z.T
        return val(i,j,k)+val(j,i,k)+val(k,i,j)
    scale=3*R**2
    a=N
    Z=np.zeros((1,3),dtype=np.int64)
    cnt=0
    peak=-scale
    offsets=np.array(list(product((0,1),repeat=3)),dtype=np.int64)
    while len(Z):
        cnt+=len(Z)
        pad=(mx*(W*a/N)**2+md*((hi-lo)/K)**2)/8+err
        limit=max(-8*10**18,int((-pad*scale).floor().lower().unique_fmpz()))
        Zs=[]
        for batch in np.array_split(Z,(len(Z)+19999)//20000):
            vertices=(batch[:,None,:]+a*offsets).reshape(-1,3)
            peakarr=H(vertices).reshape(-1,8).max(axis=1)
            peak=max(peak,int(peakarr.max()))
            Zs.append(batch[peakarr>=limit])
        Z=np.vstack(Zs)
        if len(Z)==0: break
        if a==1:
            print("FAIL",j,len(Z),peak/scale,float(pad),Z[0],flush=True)
            raise ArithmeticError("certificate inconclusive")
        a//=2
        Z=(Z[:,None,:]+a*offsets).reshape(-1,3)
        Z=Z[(Z[:,0]<=Z[:,1]) & (Z[:,1]<=Z[:,2])]
    print(j,"boxes",cnt,"finest",N//a,"peak(node only)",peak/scale,flush=True)
for j in range(K+1):check(j)
print("PASS")
