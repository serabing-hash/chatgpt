"""Continuum upper bound. Every datum used at a vertex is rounded from an Arb enclosure."""
from flint import arb as A,ctx
from pathlib import Path
import sys,json,tempfile,ctypes,subprocess,math
from multiprocessing import Pool
from functools import lru_cache
import numpy as np
ctx.prec=118
root=Path(__file__).resolve().parent
ranks=(5,7,9,11,13,23,25)
scale=10**10
W=A('6.4')
one=A(1)
pi=A.pi()
lo=A('.84')
if not __debug__:raise RuntimeError('Assertions must be enabled')
def fixed(a):
    b=a*scale
    v=int(b.mid().floor().unique_fmpz())
    assert abs(b-v)<2 and abs(v)<5*scale
    return v
def matrix(a):
    return np.ascontiguousarray(a,dtype=np.int64)
def absmax(a):
    return [max(abs(x).upper() for x in row) for row in zip(*a)]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def diff(a):return [[w-v for v,w in zip(x,y)] for x,y in zip(a,a[1:])]
def lambda_grid(U,N):
    m=N//2
    # quartic Bernstein at i/m, clamped at 1. Exact integer floor.
    data=[]
    for i in range(m+1):
        row=[math.comb(4,j)*(m-i)**(4-j)*i**j for j in range(5)]
        data.append([dot(row,c)//m**4 for c in zip(*U)])
    return matrix(data+[U[-1]]*m)
def pads(g,U,t_hi,D,P,levels):
    u=[[A(a)/scale for a in row] for row in U]
    m0=absmax(u)
    m1=[v*4*2/W for v in absmax(diff(u))]
    m2=[v*12*4/W**2 for v in absmax(diff(diff(u)))]
    t=[1]+[n*pi/2/(pi-g*t_hi) for n in ranks]
    z=[1]+[A('.16')*n for n in t[1:]]
    s=A('1.002')
    mx=dot(m2,[a+s+A('.046') for a in z])+2*dot(m1,[A('1.094')*e for e in t])+dot(m0,[A('1.187')*e*e for e in t])
    mp=dot(m0,[(a+A('.046'))*(t_hi*e)**2 for e,a in zip(t,z)])
    # Taylor bounds in T including the removable singularity in sinc
    mt=dot(m0,[2*e**2+5*e+4 for e in t])
    const=mp*(A('.16')/P)**2/8+mt*(A('.003')/D)**2/8+A('4e-8')
    out=matrix([int(((const+mx*(W/(2**v))**2/8)*scale).upper().ceil().unique_fmpz()) for v in range(levels+1)])
    assert min(out)>0 and max(out)<10**16
    return out
@lru_cache(1)
def lib(path):
    t=ctypes.CDLL(path).test
    t.restype=ctypes.c_int;t.argtypes=[ctypes.c_int]+[np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')]*6
    return t
def table(a,b,f,N):
    return np.array([fixed(a*(b*i+f).sin()) for i in range(N+1)],dtype=np.int64)
def check(args):
    path,i,D,P,levels=args
    g0,U=json.loads((root/'controls.json').read_text())[i]
    assert type(g0)==int and len(U)==5 and all(len(z)==8 and all(type(x)==int and 0<=x<=2*scale for x in z) for z in U)
    g=A(g0)/10**8
    assert lo<g<A('.845') and 1<=D<=64 and 1<=P<=64 and 10<=levels<=18
    N=2**levels
    a=A(3*i)/1000; high=A(3*(i+1))/1000 if i<29 else A('.089615')
    pad=pads(g,U,high,D,P,levels)
    lam=lambda_grid(U,N)
    counts=matrix([0]*(levels+1))
    for j in range(D+1):
        T=a+(high-a)*j/D
        w=pi/(2*(pi-g*T))
        t=[one]+[n*w for n in ranks]
        s=T.sinh()/T if i+j else one
        C=(T.cosh()-1)**2/(2*T) if i+j else A(0)
        F=matrix([table(s/2,x*W/N,-x*T*g if k else A(0),N) for k,x in enumerate(t)]).T.copy()
        for l in range(P+1):
            p=lo+A('.16')*l/P
            b=[p]+[x*(p-g) for x in t[1:]]
            A0=matrix([fixed((1 if k else -1)*x*(T*x).sinc()+C) for k,x in enumerate(b)])
            K=matrix([table((1 if k else -1)*s*s*T/2,x*W/N,T*b[k],N) for k,x in enumerate(t)]).T.copy()
            if not lib(path)(levels,lam,F,K,A0,pad,counts):
                print('bad',i,j,l,'pad',pad[-1],flush=True);return False
    print('cell',i,'lambda',g0,'T/P/depth',D,P,levels,'checked',sum(map(int,counts)),'last pad',pad[-1],flush=True)
    return True
def run(config,procs):
    with tempfile.TemporaryDirectory() as td:
        path=str(Path(td)/'boxes.so')
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-fPIC','-shared','-fsanitize=undefined','-fno-sanitize-recover=all',str(root/'triple.cpp'),'-o',path],check=True)
        with Pool(procs) as pool: results=pool.map(check,[(path,*x) for x in config],chunksize=1)
    assert all(results)
    print('PASS all requested cells')
if __name__=="__main__":
    assert len(json.loads((root/"controls.json").read_text()))==30
    run([(29,4,5,13),(28,3,5,13)]+[(i,2,3,12) for i in range(28)],int(sys.argv[1]) if len(sys.argv)>1 else 4)
