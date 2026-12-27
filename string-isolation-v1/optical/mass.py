from flint import arb as A,ctx
import ctypes as ct, json,numpy as np
from pathlib import Path
from multiprocessing import Pool
ctx.prec=105
if not __debug__:raise RuntimeError("enable assertions")
root=Path(__file__).resolve().parent
M=10**12
def low(x):return int(x.lower().floor().unique_fmpz())
def hi(x):return -low(-x)
def fix(x):
 i=low(M*x)
 assert abs(x*M-i)<2 and abs(i)<10*M
 return i
def bounds(j):
 if j<17:return (7280+j*100,7380+j*100,86,92,1,4)
 if j<21:return (7280+(j-17)*425,7705+(j-17)*425,75,86,3,4)
 if j==21:return (7280,8980,92,100,5,4)
 assert j==22
 return (7280,8980,86,92,5,4)
def work(j):
 boxes=ct.CDLL(str(root/"boxes.so")).boxes
 ip=np.ctypeslib.ndpointer(dtype=np.int64,flags="C_CONTIGUOUS")
 boxes.argtypes=[ct.c_int,ct.c_int,ct.c_int64,ct.c_int,ct.c_int,ct.c_int]+[ip]*6
 boxes.restype=ct.c_int
 Tl,Th,Pl,Ph,K,H=bounds(j)
 km,U=json.loads((root/'ctrl'/f'{j}.json').read_text(),parse_float=A)
 U=np.array(U,dtype=object)
 assert 0<=km<1 and all(0<=x<3 for x in U.flat)
 if j>=17:assert km==0
 levels=9;cells=19;h=2**levels;N=h*cells
 assert U.shape==(8,7)
 U=np.vstack((U[:1],U,np.repeat(U[-1:],11,axis=0)))
 assert U.shape==(20,7)
 K=K*2
 length=A('1.2')/7
 tl=A(Tl)/10**5;th=A(Th)/10**5;pl=A(Pl)/100;ph=A(Ph)/100
 tmax=[A(1)]+[A('.513')*n for n in [5,7,11,13,23,25]]
 pads=[]
 for i in range(cells):
    U0=[a.max(b) for a,b in zip(U[i],U[i+1])]
    U1=abs(U[i]-U[i+1])/length
    D2=sum(5*b*t+6*a*t*t for a,b,t in zip(U0,U1,tmax))
    PT=sum(a*900 for a in U0)
    PP=sum(a*t*t*th*th*(A('1.06')+(A(1) if t==1 else A('.16')*t)) for a,t in zip(U0,tmax))
    for k in range(levels+1):
        err=(D2*(length/2**k)**2+PT*((th-tl)/K)**2+PP*((ph-pl)/H)**2)/8+A('1e-9')+A('.060')*km
        pad=hi(err*M)
        assert 0<pad<2**60
        pads.append(pad)
 pads=np.array(pads,np.int64)
 iL=h+hi(A('.23')*h/length);iR=h+low(A('.31')*h/length)
 beta=low(km*M)
 L=np.array([[fix(x) for x in U[i]*(h-r)/h+U[i+1]*r/h] for i in range(cells) for r in range(h)]+[[fix(x) for x in U[-1]]],dtype=np.int64)
 cnt=np.zeros(levels+1,np.int64)
 for t0 in range(K+1):
    T=tl+(th-tl)*t0/K;g=A('.84342')-A('.034')*T if j!=22 else A('.847')
    V=A.pi()/2/(A.pi()-T*g)
    assert V<A('.513')
    J=T.sinh()/T
    C=(T.cosh()-1)**2/(2*T)
    freq=[A(1)]+[V*n for n in (5,7,11,13,23,25)]
    for p0 in range(H+1):
        p=pl+(ph-pl)*p0/H
        b=[];gs=[];ks=[]
        for n,t in enumerate(freq):
            sg=1 if n else -1
            z=T*t*((p-g) if n else p)
            b.append(fix(sg*z.sin()/T+C))
            f=z+(A('.3')-2*length)*t
            r=2*length*t/h
            gs.append([fix(J/2*(f+r*u).sin()) for u in range(N+1)])
            ks.append([fix(sg*T*J**2/2*(z+r*u).sin()) for u in range(N+1)])
        ok=boxes(iL,iR,beta,levels,cells,h,L,np.array(gs,np.int64).T.copy(),np.array(ks,np.int64).T.copy(),np.array(b,np.int64),pads,cnt)
        if not ok:
            print("FAIL",j,t0,p0,flush=True)
            return False
 print("pass",j,cnt.sum(),np.flatnonzero(cnt)[-1],flush=True)
 return True
if __name__=='__main__':
 import sys
 ids=[int(s) for s in sys.argv[1:]] or list(range(17,23))
 with Pool(3) as p:results=p.map(work,ids,chunksize=1)
 assert all(results)
 print("PASS",len(results),"parameter boxes")
