"""Checks for the all-profile inequality. Python 3.12 + python-flint 0.9.0."""
from verify import *
L,H=a('.358'),a('.973')
v0=a('.51228065')
d0=a('6e-5')
gamma=a('3.5')
p=[0,0,12,12,3,1,0]
om=[x*w for x in t]
assert v>v0+a('.003')*d0**2
assert v/a.pi()>a('.16') and v*R*w/a.pi()<a('.29')
assert a.pi()/w>H and c+a('.1')<a.pi()
assert X[1]>L and X[4]<H and X[4]/c<a('.337')
assert c/(1-(R-1)*dot(z[:4],z[4:8])-a('.00002'))<a('2.988')
assert sum(g).contains(0) and all(y>0 for y in g[1:])
assert (r[4]-R).contains(0)
ends=[L]+X[1:5]+[H]
integ=sum((ends[j+1]-ends[j])/r[j] for j in range(5))
print('integral',integ,'g',[y.str(9) for y in g])
assert integ<a('.511')
def cells(l,r,n):
    for j in range(n):yield l+(r-l)*(a(j)+a('.5','.5'))/n
def density(x,j):
    return dot(g,coeff(x,j)[0])
def P(x):
    return sum(g[i]*(2*om[i]*(x-c)).sin()/om[i] for i in J)/(4*R)
base=P(H)
cut=a('1.04')
for name,values in [
    ('left',(density(x,0) for x in cells(a(0),L,1800))),
    ('near right',(-density(x,4) for x in cells(H,cut,600))),
    ('averaged right',((P(x)-base)/(x-H) for x in cells(cut,c+a('.1'),10000)))]:
    val=min(y.lower() for y in values)
    print(name,val)
    assert val>a('.03')
ell=[((gamma/R)**2+a('.511')*T[i]).sqrt() for i in J]
K=[((gamma/R)**2+a('.511')*(t[i]+t[1])**2).sqrt() for i in J]
assert (ell[0]+d0)*d0<a('.1')
def check(h):
    A=[ell[i]+T[i]*h for i in J]
    dc=[T[i]+om[i]*A[i]**2 for i in J]
    rc=[2*om[i]*ell[i]*T[i]+om[i]*h*T[i]**2/2+4*om[i]**2*A[i]**3/3 for i in J]
    beta=max([2*h*dot(p,K)/g[1]]+[2*h*p[i]*K[i]/g[i] for i in range(2,7)])
    q=h*dot(list(map(abs,g)),rc)+h*h*sum(p[i]*(dc[i]+dc[1])**2 for i in J)
    m=2*h*sum(abs(g[i])*om[i]*ell[i] for i in J)+h*sum(p[i]*(1+2*h*(dc[i]+dc[1])) for i in J)
    print('radius',h,'beta',beta,'quadratic cost',q,'exterior cost',m)
    return beta,q,m
beta,q,m=check(d0)
assert beta<a('.38') and q<a('.345') and m<a('.005')
assert a('.36749')-q>a('.022')
assert a('.03')-m-2*a('.3675')*d0>a('.024')
assert a('.16')*a('.022')>a('.003')
print('PASS nonlinear constants')
