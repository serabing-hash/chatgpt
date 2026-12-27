"""Last optical rise exclusion. Requires python-flint 0.9.0."""
from flint import arb as A, ctx
from functools import lru_cache
ctx.prec=96
if not __debug__:raise RuntimeError('enable checks')
T=A('0.089614555 +/- 0.000000005')
V=A('0.51228078 +/- 0.00000013')
rank=[5,7,11,13,23,25]
dv=A.pi()-A.pi()/(2*V)
assert A('.07884')-dv>A('.0035') and A('.0804')-dv<A('.0051')
W=[(406,1018,1205),(406,478,1720),(406,445,1535),(523,870,3125),
   (556,726,145),(724,869,335),(869,1018,1150),(922,976,785)]
assert sum(j[2] for j in W)==10000
assert (2*T*314/1000).exp()-1<A('.058')
# Upper cell endpoint in 1e-4, slope coefficient, probes and weights,
# contact corrections and weights. All weights in 1e-3.
rows=[
(9865, 543957, [(400, 4821193), (530, 2025420), (900, 2575841)], [(2, 4255, 6426538), (5, 7765, 2113645), (5, 7965, 60717)]) ,
(9870, 566551, [(400, 5011501), (530, 2052432), (900, 2363372)], [(2, 4255, 6642105), (5, 7765, 2033810), (5, 7965, 106142)]) ,
(9880, 537096, [(400, 4571482), (530, 2002219), (900, 2841166)], [(2, 4255, 6155275), (5, 7765, 2216439)]) ,
(9890, 591091, [(400, 5111352), (530, 2091616), (900, 2332719)], [(2, 4255, 6774093), (5, 7765, 2063919), (5, 7965, 74323)]) ,
(9910, 556097, [(400, 4478787), (530, 2011578), (900, 2990509)], [(2, 4255, 6072709), (5, 7765, 2244745)]) ,
(9940, 587400, [(390, 1568705), (400, 2322066), (530, 2042619), (900, 3087512)], [(2, 4255, 5506289), (5, 7765, 2283281)]) ,
(9980, 646948, [(390, 3328011), (530, 2101794), (900, 3146938)], [(2, 4255, 4988021), (5, 7765, 2320542)]) ,
(10030, 788692, [(400, 5727388), (530, 2392031), (900, 2771333)], [(2, 4255, 7645968), (5, 7765, 2261238), (5, 7965, 9102)]) ,
(10180, 170403, [(550, 995398), (920, 7713225)], [(2, 4255, 697383), (5, 7765, 2282575)]) ,
]
def mx(seq):
    v=next(seq)
    for a in seq:
        if not a<v:v=v.max(a)
    return v
def f(u):return A(u)/1000
def cover(l,u):
    for i in range(l*2,u*2):
        yield A(2*i+1,1)/40000
results=[[] for _ in rows]
for n in rank:
    t=n*V
    B2=4*(1+t);B3=8*(1+t*t);err=A(1)/8000000
    def h(a):
        s,c=(2*(a+dv)).sin_cos()
        sn,cn=(2*a*t).sin_cos()
        return s+sn/t,2*(c+cn)
    @lru_cache(None)
    def k(j):
        if j<=0:return A(0),A(0)
        s,c=(2*f(j)).sin_cos()
        sn,cn=(2*t*f(j)).sin_cos()
        return s-sn/t,2*(c-cn)
    def radius(i,z):
        p,q,_=W[i]
        return A(max(z-10*p,10*q-z))/10000
    @lru_cache(None)
    def contact(i,z,r):
        p0,p1,_=W[i]
        if r and r<=p0:return A(0)
        def value(p):
            F,G=h(f(p)) if r==0 else (-k(r-p)[0],k(r-p)[1])
            return F+A(z-10*p)*G/10000
        return mx(value(p) for p in range(p0,p1+1))+err*(B2+radius(i,z)*B3)
    l=9860
    for i,(u,C,X,Z) in enumerate(rows):
        z0=A(l+u)/20000
        w0=sum(w for x,w in X)-sum(w for j,z,w in Z)
        assert C>=0 and all(w>0 for x,w in X) and all(w>0 and j in [2,5] for j,z,w in Z)
        def last(a):
            H,G=h(a)
            return w0*(H+(z0-a)*G)+C*G
        free=mx(last(a) for a in cover(l,u))
        free+=sum(w*contact(j,z,0) for j,z,w in Z)-sum(w*h(f(x))[0] for x,w in X)
        pad=err*(sum(w*(B2+radius(j,z)*B3) for j,z,w in Z)+sum(w*B2 for x,w in X))
        @lru_cache(None)
        def integrand(r):
            return sum(w*contact(j,z,r) for j,z,w in Z)+sum(w*k(r-x)[0] for x,w in X)
        for low,high,mass in W:
            v=mx(integrand(r) for r in range(low,high+1))+pad
            free+=2*T*mass/10000*(v*(2*T).exp()).max(v*(-2*T).exp())
        # Mean cosines against a symmetric beta(2,2) probability.
        L=A(u-9220)/10000
        def Jm(m):
            P=8*(2*(m+dv)).cos()
            Q=8*t*t*(2*t*m).cos()
            return P-P.max(A(0))*L**2/10+Q-Q.max(A(0))*(t*L)**2/10
        J=-mx(-Jm(A(2*j+1,1)/40000) for j in range(l+9220,u+9760))
        J-=8*(t*t-1)*A('.058')
        results[i].append(J-free/1000)
        l=u
    assert l==10180
    print(n,[round(float(z[-1].lower()),3) for z in results],flush=True)
print('row minima', [min(x.lower() for x in row) for row in results])
assert all(x>3 for row in results for x in row)
print('PASS')
