"""Finite comparisons for the transfer and arithmetic calculations.
Run with Python 3 and mpmath 1.3.0. No network, randomness or file inputs.
"""
from fractions import Fraction
from itertools import product
import json
from math import prod
from mpmath import mp

mp.dps = 90
j = mp.j
D = mp.diag([1, -1])
K = mp.matrix([[0,1],[1,0]])

def flip(b):
    return mp.eye(2)*mp.cosh(b)+K*mp.sinh(b)

def transfer(z, events, start, end):
    p = mp.eye(2)
    x = start
    for y, b in list(events)+[(end,mp.mpf(0))]:
        assert x <= y <= end
        a = mp.exp(z*(y-x))
        p = flip(b)*mp.diag([a,1/a])*p
        x = y
    return p

def close(x, y, tol):
    error = abs(x-y)
    if not error < mp.mpf(tol):
        raise ArithmeticError(mp.nstr(error,16))
    return error

def insertions():
    ev = [(mp.mpf(x)/100,mp.mpf(b)/100) for x,b in
          [(0,71),(5,2),(18,170),(36,31),(41,1),(54,78)]]
    end = ev[-1][0]
    min_real = mp.inf
    for u,t in product([23,46], range(41)):
        z = mp.mpf(u)/100 + j*2*t
        value = transfer(z,ev,0,end)[0,0]
        q = 0
        for k in range(1,len(ev)):
            a,b = ev[k-1][0],ev[k][0]
            m = (a+b)/2
            l = transfer(z,ev[:k],0,m)
            r = transfer(z,ev[k:],m,end)
            v,w = l[1,0]/l[0,0], r[0,1]/r[0,0]
            q += (b-a)*(1-v*w)/(1+v*w)
            close((r*D*l)[0,0]/value,(1-v*w)/(1+v*w),'1e-75')
            deriv = mp.diff(lambda c: (r*flip(c)*l)[0,0],0)/value
            close(deriv,(v+w)/(1+v*w),'1e-75')
        close(q,mp.diff(lambda s: transfer(s,ev,0,end)[0,0],z)/value,'1e-75')
        min_real=min(min_real,mp.re(q))
    assert min_real>0
    return dict(points=82,gaps_per_point=5,minimum_real_part=mp.nstr(min_real,15),
                absolute_error_bound='1e-75')

def grid():
    # Exact rational flip ratios. Compare a path enumeration to a polynomial recursion.
    r=[Fraction(i+2,i+4) for i in range(9)]
    a,b=[Fraction(1)],[r[0]]
    for s in r[1:]:
        aa,bb=a+[0],[0]+b
        a=[x+s*y for x,y in zip(aa,bb)]
        b=[s*x+y for x,y in zip(aa,bb)]
    hits=[Fraction(0)]*9
    for path in product(range(2),repeat=8):
        seq=(0,)+path+(0,)
        hits[sum(path)]+=prod(t if x!=y else 1 for x,y,t in zip(seq,seq[1:],r))
    assert hits==a
    return dict(paths=256,coefficients=[str(c) for c in hits])

def stress():
    # 96 strong layers. Weak flips occur strictly inside the 95 gaps.
    n=96
    s=[mp.tanh(40+mp.mpf(k%11)/5) for k in range(n)]
    assert all(x<1 for x in s)
    def run(z,a):
        v=0
        log=0
        den=mp.inf
        left=mp.exp(-2*z*mp.mpf('0.36')/n)
        right=mp.exp(-2*z*mp.mpf('0.64')/n)
        b=a*mp.mpf('0.0004')/n
        r=mp.tanh(b)
        for k in range(n):
            if k:
                v*=left
                log+=mp.log(mp.cosh(b)+mp.sinh(b)*v)
                v=right*(r+v)/(1+r*v)
            den=min(den,abs(1+s[k]*v))
            log+=mp.log(1+s[k]*v)
            v=(s[k]+v)/(1+s[k]*v)
        return log,den
    e=[]; margins=[]
    for z in [mp.mpf('.23')+17*j,mp.mpf('.23')+48*mp.pi*j,
              mp.mpf('.46')+48*mp.pi*j,mp.mpf('.23')+227*j]:
        roots=mp.unitroots(48)
        values=[run(z,2*w)[0] for w in roots]
        p=sum(y*sum((2*w)**(-k) for k in range(5))
              for y,w in zip(values,roots))/48
        obs,d=run(z,1)
        margins.append(d)
        e.append(close(p,obs,'1e-7'))
    return dict(taylor_degree=4,samples_on_circle=48,minimum_denominator=mp.nstr(min(margins),15),
                maximum_absolute_error=mp.nstr(max(e),12),
                smallest_one_minus_tanh=mp.nstr(1-max(s),10))

def first_modes():
    # Integrate each variable after setting the others to zero (holomorphic projection).
    p=[3,5,11]
    r=[mp.tanh(mp.mpf(t)/10) for t in [20,7,13,24]]
    h=mp.mpf('.28')
    out=[]
    for k,prime in enumerate(p):
        def real_log(u,X):
            a,b=1,r[0]
            for i,s in enumerate(r[1:]):
                y=X*prime**(-u)*b if k==i else 0
                a,b=a+s*y,s*a+y
            return mp.log(abs(a))
        v=sum(2*(real_log(h,x)-real_log(2*h,x))*x.conjugate()
              for x in mp.unitroots(256))/256
        pred=r[k]*r[k+1]*(prime**(-h)-prime**(-2*h))
        close(v,pred,'1e-65')
        out.append(mp.nstr(mp.re(v),16))
    return dict(primes=p,coefficients=out,absolute_error_bound='1e-65')

def ratios():
    # Exact coefficients of a truncated squarefree resonator.
    ps=[3,5,7,11,13]
    g={p:Fraction(1,p) for p in ps}
    B=100
    a={prod(d):prod(g[p] for p in d) for f in product(range(2),repeat=len(ps))
       for d in [[p for p,k in zip(ps,f) if k]] if prod(d)<=B}
    total=sum(c*c for c in a.values())
    coeff={}
    for u,v in product(a,repeat=2):
        rat=Fraction(u,v)
        coeff[rat]=coeff.get(rat,0)+a[u]*a[v]/total
    assert coeff[1]==1
    for r,v in coeff.items():
        assert v<=prod(g[p] for p in ps if r.numerator*r.denominator%p==0)
    for p in ps:
        assert coeff[p]==g[p]*sum(c*c for n,c in a.items() if n*p<=B and n%p)/total
    return dict(support=len(a),ratios=len(coeff),cutoff=B,prime_diagonals=[str(coeff[p]) for p in ps])

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    print(json.dumps(dict(digits=mp.dps,insertions=insertions(),grid=grid(),stress=stress(),
                          first_modes=first_modes(),arithmetic=ratios()),sort_keys=True,indent=2))
