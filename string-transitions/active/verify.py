from flint import arb as A,ctx
from pathlib import Path
from functools import lru_cache
ctx.prec=100
if not __debug__:raise RuntimeError('enable assertions')
T=A('0.089614555 +/- 0.000000005')
V=A('0.51228078 +/- 0.00000013')
rank=[5,7,11,13,23,25]
W=[(19100,127900,1205),(37780,47258,1720),(40280,43958,1535),(51980,86458,3125),
   (55330,72078,145),(72115,86358,335),(86580,102858,1150),(91880,97058,785)]
assert sum(j[2] for j in W)==10000
R=50
def lattice(i):
    l,h,_=W[i]
    return range(l//R*R,(h+R-1)//R*R+1,R)
def f(c):
    return A(c)/100000
def hii(vals):
    m=next(vals)
    for v in vals:
        if not v<m:m=m.max(v)
    return m
C=Path(__file__).with_name('dual.txt').read_text().splitlines()
out=[[] for _ in C[::3]]
for j,n in enumerate(rank):
    t=V*n
    @lru_cache(maxsize=None)
    def jets(c,ss):
        if c<=0 and ss==-1:return (A(0),A(0))
        x=2*f(c);s,d=x.sin_cos();s2,d2=(t*x).sin_cos()
        return (s+ss*s2/t,2*(d+ss*d2))
    # no memoization for arb arguments
    def probe(x,r):
        if x<f(r):return A(0)
        if not x>f(r):
            assert abs(x-f(r)) < A("1e-18")
            return A("0 +/- 1e-15")
        return (2*(x-f(r))).sin()-(2*t*(x-f(r))).sin()/t
    B2=4*(1+t);B3=8*(1+t*t);h2=f(R)**2/8
    @lru_cache(maxsize=None)
    def contact(i,zs,r,sgn):
        z=A(zs);y=lattice(i)
        if sgn==-1 and r>=y[-1]:return A(0)
        L=max(abs(z-f(y[0])).upper(),abs(z-f(y[-1])).upper())
        return hii(sgn*(jets(p-r,sgn)[0]+(z-f(p))*jets(p-r,sgn)[1]) for p in y)+h2*(B2+L*B3)
    for k in range(len(out)):
        # Contact weights are integers, comparison weights rescaled to the same sum.
        c=list(map(int,C[3*k].split()))
        aa=C[3*k+1].split();bb=C[3*k+2].split()
        a=[(int(i),z,int(w)) for i,z,w in zip(*[iter(aa)]*3)]
        b=[(A(x),int(w)) for x,w in zip(*[iter(bb)]*2)]
        assert all(i in [2,4,5,7] and w>0 for i,z,w in a)
        assert all(x>A('.191') and x<A('1.279') and w>0 for x,w in b)
        sa=sum(w for i,z,w in a);sb=sum(w for x,w in b);assert sa>0 and sb>0
        b=[(x,A(w)*sa/sb) for x,w in b]
        B=sum(w*contact(i,z,0,1) for i,z,w in a)-sum(w*((2*x).sin()+(2*t*x).sin()/t) for x,w in b)
        pad=h2*(sa*2*B2+sum(w*B3*max(abs(A(z)-f(lattice(i)[0])).upper(),abs(A(z)-f(lattice(i)[-1])).upper()) for i,z,w in a))
        def kernel(r):
            return sum(w*contact(i,z,r,-1) for i,z,w in a)+sum(w*probe(x,r) for x,w in b)
        @lru_cache(maxsize=None)
        def ke(r):return kernel(r)
        for i,(_,_,mass) in enumerate(W):
            m=hii(ke(r) for r in lattice(i))+pad
            B+=2*T*mass/10000*(m*(2*T).exp()).max(m*(-2*T).exp())
        v=c[j]-B/10000000
        out[k].append(v)
    print(n,[round(float(z[-1].lower()),7) for z in out],flush=True)
targets=['.161','.469','.026','-.305','-.633','-.234','-.203','-.147']
assert len(out)==len(targets)
for k,z in enumerate(out):
 assert all(x>A(targets[k]) for x in z)
 print('objective',C[3*k],'lower',min(a.lower() for a in z))

print("PASS")
