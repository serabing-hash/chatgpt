"""First optical jump certificate. Requires python-flint 0.9.0."""
from flint import arb as A, ctx
from functools import lru_cache
ctx.prec=96
if not __debug__:raise RuntimeError('enable checks')
T=A('0.089614555 +/- 0.000000005')
V=A('0.51228078 +/- 0.00000013')
rank=[5,7,11,13,23,25]
W=[(358,1012,1205),(377,473,1720),(402,440,1535),(519,865,3125),
   (553,721,145),(721,864,335),(865,1012,1150),(918,971,785)]
assert sum(j[2] for j in W)==10000
assert (2*T*446/1000).exp()-1<A('.084')
# Upper cell endpoint (thousandths), coefficient of -H''(a), probes and weights,
# contact corrections and weights. First point contributes the missing weight.
rows=[
(390, '0.0', [(400, '5423.27538'), (960, '86.94671'), (970, '68.58176')], [(772, '111.40976')]),
(410, '0.0', [(480, '659.98134'), (490, '846.23907'), (970, '158.11209')], [(772, '299.14368')]),
(420, '0.0', [(400, '5716.15004'), (490, '2703.63084'), (980, '191.43869')], [(792, '431.41342')]),
(425, '4.5817957', [(490, '1595.95567'), (970, '57.94637'), (980, '133.12234')], [(792, '445.0932')]),
(432, '7.4496217', [(480, '161.08898'), (490, '1538.92452'), (970, '214.72853')], [(792, '543.21138')]),
(436, '10.0994884', [(480, '2328.33738'), (970, '196.77088')], [(772, '626.68192')]),
(440, '12.2334584', [(480, '2557.40762'), (970, '212.5012')], [(772, '708.86029')]),
]
def mx(seq):
    v=next(seq)
    for a in seq:
        if not a<v:v=v.max(a)
    return v
def f(u):return A(u)/1000
def cover(l,u):
    for i in range(l*20,u*20):
        yield A(2*i+1,1)/40000
results=[[] for _ in rows]
for n in rank:
    t=n*V
    B2=4*(1+t);B3=8*(1+t*t);err=A(1)/8000000
    def h(a):
        s,c=(2*a).sin_cos()
        sn,cn=(2*a*t).sin_cos()
        return s+sn/t,2*(c+cn),-4*(s+t*sn),-8*(c+t*t*cn)
    @lru_cache(None)
    def k(j):
        if j<=0:return A(0),A(0)
        s,c=(2*f(j)).sin_cos()
        sn,cn=(2*t*f(j)).sin_cos()
        return s-sn/t,2*(c-cn)
    @lru_cache(None)
    def contact(z,r):
        if r>=864:return A(0)
        def value(p):
            F,G=h(f(p))[:2] if r==0 else (-k(p-r)[0],-k(p-r)[1])
            return F+f(z-p)*G
        return mx(value(p) for p in range(721,865))+err*(B2+f(max(z-721,864-z))*B3)
    l=358
    for i,(u,C,X,Z) in enumerate(rows):
        X=[(x,A(w)) for x,w in X];Z=[(z,A(w)) for z,w in Z]
        z0=f(l+u)/2
        w0=sum(w for x,w in X)-sum(w for z,w in Z)
        assert w0>0 and A(C)>=0 and all(w>0 for x,w in X+Z)
        def first(a):
            H,G,F,_=h(a)
            return w0*(H+(z0-a)*G)-A(C)*F
        free=mx(first(a) for a in cover(l,u))
        free+=sum(w*contact(z,0) for z,w in Z)-sum(w*h(f(x))[0] for x,w in X)
        pad=err*(sum(w*(B2+f(max(z-721,864-z))*B3) for z,w in Z)+sum(w*B2 for x,w in X))
        @lru_cache(None)
        def integrand(r):
            return sum(w*contact(z,r) for z,w in Z)+sum(w*k(x-r)[0] for x,w in X)
        for low,high,mass in W:
            v=mx(integrand(r) for r in range(low,high+1))+pad
            free+=2*T*mass/10000*(v*(2*T).exp()).max(v*(-2*T).exp())
        # Taylor at the midpoint, beta(2,2) variance 1/20
        J=-mx(-h(m)[3] for m in (A(2*j+1,1)/40000 for j in range(l*20,(442+u)*10)))
        J-=4*(1+t**4)*f(442-l)**2/5+8*(t*t-1)*A('.084')
        results[i].append(J-free)
        l=u
    assert l==440
    print(n,[round(float(z[-1].lower()),3) for z in results],flush=True)
print('row minima', [min(x.lower() for x in row) for row in results])
assert all(x>A("1.8") for row in results for x in row)
print('PASS')
