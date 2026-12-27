"""Cubic necessary condition using a quadratic bound on the even residual."""
import ctypes as ct
from pathlib import Path
from math import comb
from flint import arb,ctx
import numpy as np
import sys
if not __debug__: raise RuntimeError("Enable assertions")
ctx.prec=112
root=Path(__file__).resolve().parent
filename,upper,kind,lev,nd=sys.argv[1:]
v=arb('.51228065')
levels=int(lev)
K=int(nd)
M=10**10
T=arb('.08961456')
S,C=T.sinh(),T.cosh()-1
lo,hi,L,W,alpha=map(arb,('.078315',upper,'.07831','2.985','.44'))
pi=arb.pi();a=pi/2;d0=pi-a/v
assert T<arb('.08961457') and T>arb('.08961452')
assert lo<hi and lo>d0 and lo>L and pi-lo<L+W and hi<T and T+25*v*(T-d0)<pi
assert levels<=14 and levels>=1 and K>=1
t=np.array([arb(1)]+[v*n for n in (5,7,11,13,23,25)],dtype=object)
sh=[arb(0)]+[d0*y for y in t[1:]]
def arow(x):
    return np.array([-x.sin()]+[(y*x-h).sin() for y,h in zip(t[1:],sh[1:])],dtype=object)
U=np.array([[arb(s) for s in row.split()] for row in (root/filename).read_text().splitlines()],dtype=object)
deg=len(U)-1
assert U.shape==(deg+1,9) and all(q>=0 for q in U.flat)
print("T interval",T,"v",v,"coefficients",filename,flush=True)
# For every control: A(d+r)-A(d) >= -b-q*r^2. Increase b until proved.
A=U[:,:7];q=U[:,8];J=512;G=5
D1=(A@(t*t)+2*q)*(W/J)**2/8+2*(A@(t*t))*((hi-lo)/G)**2/8
mins=np.array([arb(0) for _ in U],dtype=object)
for j in range(G+1):
    d=lo+(hi-lo)*j/G
    drow=arow(d)
    for i in range(J+1):
        r=W*i/J
        vals=A@(arow(d+r)-drow)+q*r*r
        mins=np.array([min(x,y.lower()) for x,y in zip(mins,vals)],dtype=object)
U[:,7]=[max(x.upper(),y.upper()) for x,y in zip(U[:,7],D1-mins)]
print("certified b",[float(x) for x in U[:,7]],flush=True)
def amax(m):
    if kind=="bern":
        def split(a):
            z=[a]
            for j in range(len(a)-1):z.append((z[-1][1:]+z[-1][:-1])/2)
            return np.array([r[0] for r in z]),np.array([r[-1] for r in z[::-1]])
        blocks=[m]
        for _ in range(4): blocks=[a for b in blocks for a in split(b)]
        m=np.vstack(blocks)
    return np.array([max(abs(q).upper() for q in row) for row in m.T],dtype=object)
m0=amax(U)
m1=amax(np.diff(U,axis=0))*deg/W
m2=amax(np.diff(U,n=2,axis=0))*deg*(deg-1)/(W*W)
if kind in ('pwl','spline'):m2=m2*0
else:assert kind=='bern'
ad=np.array([hi]+[y*(hi-d0) for y in t[1:]],dtype=object)
H0=ad+S+S*S/2
H1=(S+S*S)*t
H2=(S+2*S*S)*t*t
mx=m2[:7]@H0+2*(m1[:7]@H1)+m0[:7]@H2+m2[7]*C*C/2
mx+=m2[8]*(C*S*S/2*(W*W+2*alpha*W)+C*C*(alpha**2+alpha*C*W))
mx+=4*m1[8]*C*S*S*(W+alpha)+4*m0[8]*C*S*S
md=m0[:7]@((ad+S*S/2)*t*t)
print("Hessian bounds",mx,md,flush=True)
assert all(x<20 for x in U.flat)
cells=deg-1 if kind=='spline' else (deg if kind=='pwl' else 1)
def segment(i):
    return np.array([U[i] if not i else (U[i]+U[i+1])/2, U[i+1],U[i+2] if i==cells-1 else (U[i+1]+U[i+2])/2])

h=2**levels
N=cells*h
def fix(row):
    out=[]
    for x in row:
        j=int((x*M).lower().floor().unique_fmpz())
        assert abs(x*M-j)<2 and abs(j)<20*M
        out.append(j)
    return out
def ell(i):
    if kind=='spline':
        ix=min(i//h,cells-1)
        p=segment(ix); r=arb(i-ix*h)/h
        return (1-r)**2*p[0]+2*r*(1-r)*p[1]+r**2*p[2]
    if kind=='pwl':
        ix=min(i//h,deg-1); r=arb(i-ix*h)/h
        return (1-r)*U[ix]+r*U[ix+1]
    b=np.array([arb(comb(deg,j)*i**j*(N-i)**(deg-j))/N**deg for j in range(deg+1)],dtype=object)
    return b@U
radii=[W*i/N for i in range(N+1)]
z=arb(0)
def g(r):
    x=L+r
    return [S/2*(x*y-u).sin() for y,u in zip(t,sh)]+[z,z]
def k(d,r):
    return list(S*S/2*arow(d+r))+[z,C*S*S/2*(r*r-2*alpha*r)+C*C*(alpha**2+alpha*C*W)]
elltab=np.array([fix(ell(i)) for i in range(N+1)],dtype=np.int64)
gtab=np.array([fix(g(r)) for r in radii],dtype=np.int64)
# 9 columns, four bracket vectors, exact multiplier and bracket bounded by 20 and 1.
# 9*(20*8+1*2) / M < 1500/M
err=arb(1500)/M+arb('2e-8')*max(sum(row).upper() for row in U)
pads=[]
for i in range(cells):
    if kind=='pwl':
        m0=amax(U[i:i+2])
        m1=amax(np.diff(U[i:i+2],axis=0))*deg/W
        mx=2*(m1[:7]@H1)+m0[:7]@H2+4*m1[8]*C*S*S*(W+alpha)+4*m0[8]*C*S*S
        md=m0[:7]@((ad+S*S/2)*t*t)
    if kind=='spline':
        V=segment(i)
        m0=amax(V);m1=amax(np.diff(V,axis=0))*2*cells/W
        m2=amax(np.diff(V,n=2,axis=0))*2*cells*cells/(W*W)
        mx=m2[:7]@H0+2*(m1[:7]@H1)+m0[:7]@H2+m2[7]*C*C/2
        mx+=m2[8]*(C*S*S/2*(W*W+2*alpha*W)+C*C*(alpha**2+alpha*C*W))
        mx+=4*m1[8]*C*S*S*(W+alpha)+4*m0[8]*C*S*S
        md=m0[:7]@((ad+S*S/2)*t*t)
    for j in range(levels+1):
        pad=err+(mx*(W/(cells*2**j))**2+md*((hi-lo)/K)**2)/8
        u=int((pad*10**12).upper().ceil().unique_fmpz())
        assert 0<u<2**59
        pads.append(u)
pads=np.array(pads,dtype=np.int64)
boxes=ct.CDLL(str(root/"local.so")).boxes
ip=np.ctypeslib.ndpointer(dtype=np.int64,flags="C_CONTIGUOUS")
boxes.argtypes=[ct.c_int,ct.c_int,ct.c_int]+[ip]*6
boxes.restype=ct.c_int
for j in range(K+1):
    d=lo+(hi-lo)*j/K
    btab=np.array(fix(list((1-C*C/2)*arow(d))+[C*C/2,z]),dtype=np.int64)
    ktab=np.array([fix(k(d,r)) for r in radii],dtype=np.int64)
    count=np.zeros(levels+1,dtype=np.int64)
    good=boxes(levels,cells,h,elltab,gtab,ktab,btab,pads,count)
    print(j,int(sum(count)),int(np.nonzero(count)[0][-1]),bool(good),flush=True)
    if not good: raise ArithmeticError("certificate inconclusive")
print("PASS")
