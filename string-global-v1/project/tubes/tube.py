"""Validated normalized shooting and stationary continuation on the contrast axis.
All operations entering certificates use Arb, with formal series and interval Taylor remainders.
"""
from flint import arb as A,arb_mat as Mat,arb_series as S,ctx
from pathlib import Path
import sys, time
ctx.prec=160
ctx.cap=13
pi=A.pi()
Z=A(0); B1=A(1); ball=A(0,1)
ranks=[[5,7,9,11,23,25],[5,7,11,13,23,25],[5,7,11,13,23,25]]
seedpath=Path(__file__).with_name('seeds.txt')
seeds=[[A(x) for x in line.split()] for line in seedpath.read_text().strip().splitlines()]
def eye(n):
    return Mat([[int(i==j) for j in range(n)] for i in range(n)])
I=eye(16); dI=I.tolist()
def norm(M):
    return max(sum(abs(a) for a in row).upper() for row in M.tolist())
def magn(z):return max(abs(a).upper() for a in z)
def vect(x):return Mat([[a] for a in x])
def col(X):return [row[0] for row in X.tolist()]

class J:
    """Scalar or formal series with directional derivatives."""
    def __init__(self,x,d):
        self.a=x
        self.d=d
    def __add__(self,o):
        if not isinstance(o,J):
            return J(self.a+o,self.d)
        return J(self.a+o.a,[x+y for x,y in zip(self.d,o.d)])
    __radd__=__add__
    def __neg__(self):return J(-self.a,[-x for x in self.d])
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return -self+o
    def __mul__(self,o):
        if not isinstance(o,J):return J(self.a*o,[x*o for x in self.d])
        return J(self.a*o.a,[x*o.a+self.a*y for x,y in zip(self.d,o.d)])
    __rmul__=__mul__
    def unary(self,x,r):return J(x,[r*d for d in self.d])
    def __truediv__(self,o):
        if not isinstance(o,J):return self*(1/o)
        return self*o.unary(1/o.a,-1/(o.a*o.a))
    def sqrt(self):
        t=self.a.sqrt()
        return self.unary(t,1/(2*t))
    def sin_cos(self):
        y,u=self.a.sin_cos()
        return self.unary(y,u),self.unary(u,-y)
    def sin(self):
        y,u=self.a.sin_cos()
        return self.unary(y,u)
    def cos(self):
        y,u=self.a.sin_cos()
        return self.unary(u,-y)

def ss(x,D):
    """sin(Dx)/D including D=0. D is independent of differentiation variables."""
    if isinstance(x,J):return x.unary(ss(x.a,D),(D*x.a).cos())
    b=D*x
    if not isinstance(x,S):return x*b.sinc()
    # Cauchy on the unit circle of the finite input polynomial. The discarded
    # tail contributes at most 2/41! to every normalized coefficient.
    assert sum(abs(c) for c in x.coeffs())<1 and sum(abs(c) for c in b.coeffs())<1
    r=b*b; t=S([B1])
    for j in range(19,0,-1):t=B1-t*r/((2*j)*(2*j+1))
    v=x*t
    return v+S([A(0,'1e-48')]*ctx.cap)

def system(z,k,D):
    s,p,q=z[:4],z[4:8],z[8:14]
    T,B=z[14:]
    O=s[0]*0
    data=[sum(p[:i],O) for i in range(4,-1,-1)]
    levels=[1+D*e for e in data]
    w=[e.sqrt() for e in levels]
    lengths=[1-s[3],s[3]-s[2],s[2]-s[1],s[1]-s[0],s[0]]
    opt=[a*b for a,b in zip(lengths,w)]
    L=sum(opt)
    # Ground tL=pi-D*T, odd tL=n*(pi/2-D*B).
    W,H=[[O]*4 for _ in range(2)]
    eq=[]
    wp=[p[3-i]/(w[i]+w[i+1]) for i in range(4)]
    for l,n in enumerate([0]+ranks[k]):
        if k==1 and n==13:
            eq.append(q[3])
            continue
        t=(n*(pi/2-D*B) if l else pi-D*T)/L
        u,d=O,O+B1
        vals,areas=[],[]
        end=(-1 if n%4==3 else 1)*ss(n*B,D) if l else ss(T,D)
        for i,(rho,length) in enumerate(zip(levels,lengths)):
            y,b=d/w[i],t*w[i]
            sn,cs=(b*length).sin_cos()
            areas.append((u*u+y*y)*length/2+(u*u-y*y)*sn*cs/(2*b)+u*y*sn*sn/b)
            u,d=u*cs+y*sn,d*cs-u*w[i]*sn
            vals.append((u,d))
            if i<4:
                angle=t*sum(opt[i+1:])
                end+=wp[i]*u*(angle.sin() if l else -angle.cos())
        eq.append(end)
        fac=(-q[l-1] if l else O+B1)/sum(a*r for a,r in zip(areas,levels))
        for j in range(4):
            u,d=vals[3-j]
            W[j]+=sum(areas[:4-j])*fac*(2*pi)
            H[j]-=u*u*fac
    return eq+[a-W[3] for a in W[:3]]+H+[sum(p)-1,sum(q)-1]
def convert(z,k):
    s,p,q=z[:4],z[4:8],z[8:14]
    M,eta,D=z[14:]
    c=-D*eta+pi
    v=(D*M/(4*pi)).exp()/2
    levels=[1+D*sum(p[:i]) for i in range(4,-1,-1)]
    w=[e.sqrt() for e in levels]
    lengths=[1-s[3],s[3]-s[2],s[2]-s[1],s[1]-s[0],s[0]]
    L=sum(a*b for a,b in zip(lengths,w))
    return s+p+q+[(pi-c*L)/D,(pi/2-v*c*L)/D]
def predict(z,k,D):
    for _ in range(12):
        f=system([J(x.mid(),d) for x,d in zip(z,dI)],k,D)
        G=Mat([x.d for x in f]).inv().mid()
        corr=col(G*vect([x.a for x in f]))
        z=[(x.mid()-y.mid()).mid() for x,y in zip(z,corr)]
        if magn(corr)<A('1e-30'):return z,G
    raise ArithmeticError("seed too far")
def polynomial(z,k,D,h,m):
    z,G=predict(z,k,D)
    m0=ctx.cap
    p=[[a.mid()] for a in z]
    for j in range(1,m+1):
        ctx.cap=j+1
        f=system([S(x) for x in p],k,S([D,h]))
        corr=col(G*vect([x[j] for x in f]))
        for i,x in enumerate(corr):p[i].append(-x.mid())
    ctx.cap=m0
    return p
def evalp(p,u):
    s=p[-1]
    for a in reversed(p[:-1]):s=s*u+a
    return s
def evalps(p,u):return [evalp(r,u) for r in p]
def tmodel(p,k,D,h,m,rad):
    """Taylor enclosure on [-1,1] for Jacobian and residual along p."""
    ans=[]
    for center in [Z,ball]:
        ctx.cap=m+1
        test=S([center,B1])
        z=evalps(p,test)
        d=test*h+D
        # evaluated Jacobian at tube around p
        g=system([J(x+rad*ball,di) for x,di in zip(z,dI)],k,d)
        # evaluated residual at p
        f=system(z,k,d)
        pert=system([x+rad*ball for x in z],k,d)
        jj=range(m) if center.is_zero() else [m]
        for j in jj:
            F=vect([x[j] for x in f])
            L=Mat([[y[j] if isinstance(y,S) else (y if not j else Z) for y in x.d] for x in g])
            ans.append((F,L,vect([j*x[j] for x in pert])))
    return list(zip(*ans))
def test(p,k,D,h,rad,m=10,olev=5,verbose=False):
    F,L,pert=tmodel(p,k,D,h,m,rad)
    G=[L[0].mid().inv().mid()]
    for a in range(1,olev+1):
        P=sum((G[a-i]*L[i].mid() for i in range(1,a+1)),Mat(16,16))
        G.append(-(P*G[0]).mid())
    def bound(X,b0):
        v=[]
        for a in range(m+olev+1):
            P=sum((G[a-i]*X[i] for i in range(max(0,a-olev),min(m,a)+1)), -b0 if not a else Mat(16,b0.ncols()))
            v.append(norm(P))
        if verbose:print([float(y) for y in v])
        return sum(v)
    lip=bound(L,I)
    err=bound(F,Mat(16,1))
    der=bound(pert,Mat(16,1))/h/(1-lip) if lip<1 else A(1000)
    return lip,err,der
# The decimal endpoints are only for coverage, not definitions of the event values.
pieces=[40,96,64]
def edges(k):
    ds=[Z,A('.13131756456072700038558'),A('.26612167393576578607587'),A('.43112121752517449668392')]
    pad=A('1e-20')
    return ds[k]-(pad if k else Z),ds[k+1]+pad
