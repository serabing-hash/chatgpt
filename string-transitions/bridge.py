"""Rigorous witness and assumptions for the 27-rank theorem."""
from flint import arb,ctx
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).parent/'rank'/'range'))
import window
if not __debug__: raise RuntimeError("Use Python without -O")
ctx.prec=144
pi=arb.pi()
a=pi/2
threshold=arb("0.51228065")
R=arb("1.431121215")
T=R.log()/4
Tmax=arb("0.08961456")
assert arb("0.08961452")<T<Tmax and arb("1.431121267")<(4*Tmax).exp()
assert R<arb("1.43112121752516")<arb("1.43112121752519")<arb("1.431121267")
pos=list(map(arb,['0.4206777671211537','0.6791244819522466','0.7508464620446552','0.9452732850242680']))
m=list(map(arb,['0.3700099049134428','0.1476750432522261','0.2434400099786887']))
m.append(1-sum(m))
assert all(p>0 for p in m) and 0<pos[0]<pos[1]<pos[2]<pos[3]<pi-T
def shift(t,sign):
    r=arb(0)
    for y,p in zip(pos,m):
        s,c=(2*(t*y+r)).sin_cos()
        h=sign*(p*T).tanh()
        r+=(h*s/(1-h*c)).atan()
    return r
L=pi-shift(arb(1),1)
assert L>pos[-1]
bounds=[]
for n in range(3,59,2):
    t=n*threshold
    margin=n*a-(t*L+shift(t,-1))
    assert margin>arb("8e-9")
    bounds.append(margin)
assert 59*(a-threshold*L)>T
print('least angular slack through rank 57',min(bounds,key=lambda x:float(x)))
print('tail angular slack at 59',59*(a-threshold*L)-T)
N=57
T=arb('0.09')
W=arb('0.516')
assert (a+T/N)/(pi-T)<W
assert 29*T*W+T<pi and 5*W/4<T.cos()
assert arb(8399)/10000>arb(2)/N
assert 1-(29*T/N)**2/6>arb('0.99')
for A in (window.A,window.B):
    M=arb(sum(n*k for n,k in zip(range(5,30,2),A)))/10**8
    assert M*arb('0.99')/2>2 and arb('4.1')<M<arb('5.051')
assert arb(1243)*arb('.00161')/2>1
assert arb('0.512287')-threshold<arb('0.000006351')
print('R endpoints',R,(4*Tmax).exp())
print('PASS')

