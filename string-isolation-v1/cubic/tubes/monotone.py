"""Monotonicity of score and normalized minimum phase loss."""
from ranks import *
def geom(x):
    # J=log(1+D)/D, K=-J'.  Direct polynomial evaluation and uniform tail bounds.
    assert abs(x)<A('.44')
    y=Z; z=Z
    for n in range(49,-1,-1):
        y=B1/(n+1)-x*y
        z=A(n+1)/(n+2)-x*z
    r=A('.44')**50/(1-A('.44'))
    return y+r*ball,z+r*ball
def slope(k,i,u):
    c,h,p=block(k,i)
    z=model(p,h,u,True)
    T,B=z[14:]
    d=c+h*u
    y,z=geom(d)
    D=S([d,B1])
    J=S([y,-z])
    v=(pi/2-D*B)/(pi-D*T)
    g=4*(T-2*B)/((1-2*D*B/pi)*J)
    return v[1],g[1]
def monotone(k,i,r=8):
    rhs=[slope(k,i,A(2*j+1-r)/r+ball/r) for j in range(r)]
    v=max(abs(a) for a,b in rhs)
    return min(a.lower() for a,b in rhs),max(a.upper() for a,b in rhs),min(b.lower() for a,b in rhs),max(b.upper() for a,b in rhs)
if __name__=='__main__':
    for k,n in enumerate(pieces):
        v=[monotone(k,i) for i in range(n)]
        print(k,*[float(vv(y)) for vv,y in zip([min,max,min,max],zip(*v))])
