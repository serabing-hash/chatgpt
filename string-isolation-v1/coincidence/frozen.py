"""A certified simple zero for a fixed shape. Requires validated reference tubes."""
from pathlib import Path
import os, sys
sys.path.insert(0, str(Path(os.environ["TUBES"]).resolve()))
from query import A, Z, pi, block, pieces, evalps, ball, RADIUS
from events import J, eye
if not __debug__: raise RuntimeError("Enable assertions")
D=A(2)/5
for i in range(pieces[2]):
    a,h,p=block(2,i)
    u=(D-a)/h
    if abs(u)<1: break
assert abs(u)<1
z=[x+RADIUS*ball for x in evalps(p,u)]
edges=[Z]+z[:4]+[A(1)]
mass=[Z]+[sum(z[4:4+j]) for j in range(1,4)]+[A(1)]
dx=[b-a for a,b in zip(edges,edges[1:])]
length=sum(x*(1+D*m).sqrt() for x,m in zip(dx,mass))
base=(pi/2-D*z[15])/length
unit=eye(17).tolist()
d=J(D,unit[0])
def slope(n):
    t=J(n*base,unit[1])
    U,V=J(1),J(0)
    for l,m in zip(dx,mass):
        k=(1+d*m).sqrt()
        s,c=(t*k*l).sin_cos()
        U,V=U*c+V*s/k,V*c-U*k*s
    assert U.a.contains(0) and abs(U.d[1])>0
    return -U.d[0]/U.d[1]/n
g=slope(5)-slope(7)
print("Fixed-shape derivative of t5/5-t7/7 at R=7/5:",g)
assert A(".00940889")<g<A(".00940890")
print("PASS simple isolated zero of the normalized frequency difference")
