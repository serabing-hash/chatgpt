"""Uniform simplex/determinant certificate for 0 < R-1 <= .001.
Read the section on the affine probability coordinate for the error bounds.
Uses seed.txt, design.py and the physical dual certificate.
"""
from flint import arb as A, ctx
from pathlib import Path
from functools import lru_cache
if not __debug__:raise ArithmeticError('Enable assertions')
ctx.prec=140
pi=A.pi()
seed=[A(x) for x in (Path(__file__).resolve().parent/'seed.txt').read_text().split()]
D=A('.001')
R=1+D
q=seed[8:14]
N=[5,7,9,11,23,25]
T=[A(n)/2 for n in N]
a=[x*pi for x in seed[:4]]
ep=[u*(R**2-1)+D*A('.26')*R**2 for u in q]
eps=A('.00125')
assert pi*D*(A('.07')+seed[3]+A('.07')*D)<eps
assert (D*(seed[14]+A('.40')*D)/(4*pi)).exp()<1+A('.1')*D
assert (A(25)/2+1)*D/4<pi/2
l=A('.27');r=A('1.20')
assert a[0]-eps>l and a[-1]+eps<r
def bound(span,nom):
    dt=A('.1')*D
    err=sum((t*(1+dt)+1)*w + dt*t*u+
            2*span*(1+dt+A('.1'))*D*t*(t+1)*u for t,w,u in zip(T,ep,q))
    return R**4*(nom+R*R.sqrt()*err)
for left,right,nom,bnd in [(l,r,A('.695'),A('.79')),(A(0),pi,A('1.523'),A('1.72'))]:
    @lru_cache(None)
    def rows(k,i):
        x=left+(right-left)*A(i).union(A(i+1))/(2**k)
        b,c=(2*x).sin_cos()
        h=[(n*x).sin_cos() for n in N]
        return b,[((c+v)/2,-u/2) for u,v in h]
    def box(k,i,j):
        if j>i:return 0
        assert k<=18,(k,i,j)
        _,s=rows(k,i)
        b,v=rows(k,j)
        val=sum(w*(-b*ks+t*(kv*hs-hv*ks)) for w,t,(ks,hs),(kv,hv) in zip(q,T,s,v))
        if abs(val)<nom:return 1
        return sum(box(k+1,2*i+p,2*j+m) for p in (0,1) for m in (0,1))
    count=box(0,0,0)
    chk=bound(right,nom)
    print('PASS nominal kernel and perturbation to all competitors',nom.str(5),count,chk.str(10),flush=True)
    assert chk<bnd
# Exterior cost, by site-centered translations. Uniform nominal lower
# slope is checked on the slight extension of the translated interval.
def L(x):
    return -sum(w*((2*x).sin()/4+(n*x).sin()/(2*n)) for w,n in zip(q,N))
def ext(i,u,v,k=0):
    assert k<24,(i,u,v)
    if L(u.union(v))-L(a[i])>A('.094')*abs(u.union(v)-a[i]):return 1
    m=(u+v)/2
    return ext(i,u,m,k+1)+ext(i,m,v,k+1)
num=ext(0,-eps,l+eps)+ext(3,r-eps,pi+eps)
ke=R*sum(ep)+sum(w*((1+R.sqrt())*(pi*t*R.sqrt()*D*(A('1.1')+A('.1')*D)+t*eps)+eps)
                 for w,t in zip(q,T))+R*(R**2-1)
assert ke<A('.042')
assert (A('.094')-ke)/R**2 > A('.05')
print('PASS exterior growth, cells',num,'kernel error',ke.str(10))
# Bootstrap in W_1. Fixed bounds furnished by the physical certificate.
A0=R**2*(1+pi*D)
C=A('.79')*A0**2/2
K=20*R**2*A0*A('1.72')
def cg(w):
    assert K*D*w<1
    return C/(1-K*D*w)
def wg(c):
    assert 2*pi*R**2*(D*c/A('.09')).sqrt()<1
    return A('.11')*pi*R**2/(1-2*pi*R**2*(D*c/A('.09')).sqrt())
c1=cg(pi)
w1=wg(c1)
c2=cg(w1)
w2=wg(c2)
print('PASS first and second W bounds',c1.str(8),w1.str(8),c2.str(8),w2.str(8))
c0=(1/R-pi*D*R**2)/(pi*R)
M=42*2*R**10*R.sqrt()*(1+A('.1')*D)*(1+pi*D)**2
rho=(M*D*w2+A('5.29')*2*R*(c2*D).sqrt()+A('3.5')*D*R.sqrt()*A0/pi)/c0
print('W contraction',rho.str(10))
assert rho<A('.841087') and c2<A('.408') and w2<A('.601')
print('PASS uniform global comparison for 0 < R-1 <= .001')
