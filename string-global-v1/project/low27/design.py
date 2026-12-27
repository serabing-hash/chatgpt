"""Arb verification of the finite six-rank saddle emerging at R=1.
The independent variable for the Taylor enclosures is D=R-1.
"""
from pathlib import Path
from flint import arb as A, arb_mat as M, arb_series as S, ctx
ctx.prec=256
ctx.cap=12
pi=A.pi()
ranks=[5,7,9,11,23,25]
if not __debug__:raise RuntimeError("Run with assertions")
dim=16
class J:
    def __init__(self,x,d=None):
        self.a=x if isinstance(x,S) else S([x])
        self.d=[S([0])]*dim if d is None else d
    def __add__(self,o):
        if not isinstance(o,J):
            return J(self.a+o,self.d)
        return J(self.a+o.a,[x+y for x,y in zip(self.d,o.d)])
    __radd__=__add__
    def __neg__(self):
        return J(-self.a,[-x for x in self.d])
    def __sub__(self,o):
        return self+(-o)
    def __rsub__(self,o):
        return -self+o
    def __mul__(self,o):
        if not isinstance(o,J):
            return J(self.a*o,[x*o for x in self.d])
        return J(self.a*o.a,[x*o.a+self.a*y for x,y in zip(self.d,o.d)])
    __rmul__=__mul__
    def unary(self,x,r):
        return J(x,[r*d for d in self.d])
    def __truediv__(self,o):
        if not isinstance(o,J):
            return J(self.a/o,[x/o for x in self.d])
        return self*o.unary(1/o.a,-1/o.a**2)
    def sqrt(self):
        t=self.a.sqrt()
        return self.unary(t,1/(2*t))
    def exp(self):
        y=self.a.exp()
        return self.unary(y,y)
    def sin_cos(self):
        y,u=self.a.sin_cos()
        return self.unary(y,u),self.unary(u,-y)

def equations(z,D):
    s,p,q=z[:4],z[4:8],z[8:14]
    score,eta=z[14:]
    c=-D*eta+pi
    v=(D*score/(4*pi)).exp()/2
    ts=[c]+[c*v*n for n in ranks]
    levels=[1+D*sum(p[:i]) for i in range(4,-1,-1)]
    x=[J(0)]+[1-y for y in s[::-1]]+[J(1)]
    W,H=[[J(0)]*4 for _ in range(2)]
    eq=[]
    for l,t in enumerate(ts):
        u,d=J(0),J(1)
        vals,areas=[],[]
        for i,rho in enumerate(levels):
            L,w=x[i+1]-x[i],rho.sqrt()
            y,b=d/w,t*w
            sn,cs=(b*L).sin_cos()
            areas.append((u*u+y*y)*L/2+(u*u-y*y)*sn*cs/(2*b)+u*y*sn*sn/b)
            u,d=u*cs+y*sn,d*cs-u*w*sn
            vals.append((u,d))
        eq.append(d if l else u)
        fac=(-q[l-1] if l else J(1))/sum(a*r for a,r in zip(areas,levels))
        for j in range(4):
            u,d=vals[3-j]
            W[j]+=sum(areas[:4-j])*fac*(2*pi)
            H[j]-=u*u*fac
    eq+=[a-W[3] for a in W[:3]]+H+[sum(p)-1,sum(q)-1]
    return eq
I=M([[int(i==j) for j in range(dim)] for i in range(dim)])
def norm(M):
    return max(sum(abs(a) for a in row).upper() for row in M.tolist())
def calc(coeffs,shift=0,unc=0):
    h=S([shift,1])
    Y=[S([A(0,unc)]) for _ in range(dim)]
    for j,row in enumerate(coeffs):
        Y=[y+h**j*c for y,c in zip(Y,row)]
    return equations([J(y,[S([x]) for x in row]) for y,row in zip(Y,I.tolist())],J(h))
def read(a,k):
    return M([[r.a[k+(i<7)]] for i,r in enumerate(a)]),M([[e[k+(i<7)] for e in r.d] for i,r in enumerate(a)])
z=[A(t).mid() for t in (Path(__file__).with_name("seed.txt")).read_text().split()]
eta=pi/2*sum(p*(1-x+(2*pi*x).sin()/(2*pi)) for p,x in zip(z[4:8],z[:4]))
z.append(eta.mid())
def predictor(n):
    co=[z]
    a=calc(co);f,L=read(a,0)
    B=L.inv().mid()
    r=A("1e-50")
    assert norm(B*f)<r/2 and norm(I-B*read(calc(co,0,r),0)[1])<A("1e-30")
    print("PASS regular root at zero")
    co=[[x+A(0,r) for x in z]]
    a=calc(co)
    for j in range(1,n+1):
        rhs=read(a,j)[0]
        co.append([x.mid() for x in (-B*rhs).entries()])
        a=calc(co)
    print('first coefficients',[x.str(6) for x in co[1]])
    return co,B,a
def certificate(co,B,a,diam,rad,k):
    dom=A(0).union(A(diam));r=A(rad)
    f=calc(co,dom);l=calc(co,0,r);Jdom=calc(co,dom,r)
    err=norm(B*read(f,k)[0])*A(diam)**k
    lip=norm(B*read(Jdom,k)[1])*A(diam)**k
    for j in range(k):
        if j:err+=norm(B*read(a,j)[0])*A(diam)**j
        lip+=norm(I*int(j==0)-B*read(l,j)[1])*A(diam)**j
    print('image and derivative bounds',err.str(5),lip.str(5))
    assert lip<A('.415') and err<A('4e-20') and err<r/2
    print("PASS predictor tube, diameter upper",diam,"radius",rad)
    rate=[sum(y*dom**j for j,y in enumerate(col))+A(0,r/A(diam)) for col in zip(*co[1:])]
    for i,(a,b,t) in enumerate(((0,4,'.067'),(4,8,'.244'),(8,14,'.250'),(14,15,'.400'),(15,16,'1.109'))):
        x=max(abs(t0).upper() for t0 in rate[a:b])
        print("absolute secant bound",i,x.str(10))
        assert x<A(t)
    return [y+dom*r0 for y,r0 in zip(co[0],rate)]
def tests(z,d):
    s,p,q=z[:4],z[4:8],z[8:14]
    score,eta=z[14:]
    c=-d*eta+pi
    v=(d*score/(4*pi)).exp()/2
    w=[(1+d*sum(p[:i])).sqrt() for i in range(4,-1,-1)]
    x=[A(0)]+[1-y for y in s[::-1]]+[A(1)]
    length=[x[i+1]-x[i] for i in range(5)]
    optical=sum(a*b for a,b in zip(length,w))
    out=[pi/2-v*c*optical,pi-c*optical]
    for n in range(3,73,2):
        if n in ranks:continue
        u,m=S([0]),S([1])
        for L,y in zip(length,w):
            sn,cs=(n*c*v*L*y).sin_cos()
            u,m=u*cs+(m/y)*sn,m*cs-u*y*sn
        out.append((-1)**((n-1)//2)*m)
    return out
def verify_spectrum(box,diam,co):
    assert all(x>0 for x in box)
    assert all(x<y for x,y in zip(box[:4],box[1:4])) and box[3]<1
    assert min(x.lower() for x in box[8:14])>A('.0067')
    end=A(diam);dom=A(0).union(end)
    def profile(h):
        return [sum(h**j*u for j,u in enumerate(col))+A(0,'1e-12') for col in zip(*co)]
    at0=tests(profile(S([0,1])),S([0,1]))
    full=tests(profile(S([dom,1])),S([dom,1]))
    def div(a,b):
        return sum(a[j+1]*dom**j for j in range(8))+b[9]*dom**8
    tail,ground,*rest=[div(a,b) for a,b in zip(at0,full)]
    assert tail>A('.00343') and tail<A('.01') and abs(ground)<1
    assert all(x>A('.001') for x in rest)
    assert (71*A('.01')+A('.25'))*end < pi/2 and (1+A('.25'))*end<pi/2
    print("PASS all ranks: inactive residuals / D >",min(x.lower() for x in rest).str(6),"tail deficit / D",tail.str(8))
    return True
if __name__=='__main__':
    co,B,a=predictor(6)
    for diam in ['.001']:
        box=certificate(co,B,a,diam,'1e-12',10)
        verify_spectrum(box,diam,co)
