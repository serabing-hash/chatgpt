"""Evaluate the certified candidate over any D interval intersected with [0,R3-1].
Call score(arb(...)) -> (v, (pi-pi/(2*v))/(log(1+D)/4)).
The input denotes D=R-1. This is not an upper bound on unrestricted optimizers.
"""
from pathlib import Path
import json
from tube import *
from functools import lru_cache
RADIUS=A('1e-16')
@lru_cache(None)
def load():
    blocks=json.loads(Path(__file__).with_name('branch.json').read_text())
    assert [len(row) for row in blocks]==pieces
    return [[[[A(t) for t in row] for row in p] for p in block] for block in blocks]
def block(k,i):
    n=pieces[k]
    a,b=edges(k)
    D=a+(b-a)*(2*i+1)/(2*n)
    h=(b-a)/(2*n)
    return D,h,load()[k][i]
def phi(x):
    """D/log(1+D) at a point."""
    if abs(x)<A('1e-15'):return B1+abs(x)*ball
    return x/x.log1p()
def scores(T,B,d):
    den=1-2*d*B/pi
    v=B1/2+d*(T-2*B)/(2*(pi-d*T))
    d0=4*(T-2*B)*phi(d.lower()).union(phi(d.upper()))/den
    return v,d0
def query(D):
    D=A(D)
    for k,n in enumerate(pieces):
        a,b=edges(k)
        if D<a or D>b:continue
        t=(D-a)/(b-a)*n
        lo=max(0,int(t.lower().floor().unique_fmpz())-1)
        hi=min(n-1,int(t.upper().ceil().unique_fmpz())+1)
        for i in range(lo,hi+1):
            c,h,p=block(k,i)
            if not D.overlaps(c+h*ball):continue
            u=((D-c)/h)
            if not u.overlaps(ball):continue
            u=u.intersection(ball)
            d=D.intersection(c+h*u)
            yield k,i,d,[evalp(row,u)+RADIUS*ball for row in p]
def score(D):
    out=None
    for k,i,d,z in query(D):
        v,d0=scores(*z[14:],d)
        out=(v,d0) if out is None else (out[0].union(v),out[1].union(d0))
    if out is None:raise ValueError('D outside the certified interval')
    return out
def tight(D):
    """Endpoint enclosure. Interpret D within the certified range, clipping both ends."""
    D=A(D)
    cap=seeds[2][-1]+A(0,'1e-24')
    left=D.lower().max(Z).min(cap)
    right=D.upper().max(Z).min(cap)
    lo=score(left); hi=score(right)
    return tuple(a.union(b) for a,b in zip(lo,hi))
if __name__=='__main__':
    for d in [Z,A('0.01'),A('0.2'),A('0.403'),Z.union(A('.43113'))]:
        print('D',d,'score and minimum normalized phase loss',tight(d))
