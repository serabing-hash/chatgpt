"""An explicit six-layer obstruction to the small N margin test in Separated.md."""
from verify import a,z,D,R,c,X,v,ctx
# Every decimal defining the competitor is exact, enclosed by Arb.
cent=a('.2731882593550662')
delta=a('1e-8')
pos=[a('.1578622490891571'),a('.2488975070141352'),cent-delta,cent+delta,a('.3364280712824408')]
half=a('.2505812088943523')/2
mass=[a('.3294347379985429'),a('.1475527797381933'),half,half]
mass.append(1-sum(mass))
assert all(x>0 for x in mass)
nodes=[a(0)]+pos+[a(1)]
layers=[(nodes[j+1]-nodes[j], (1+D*sum(mass[:j])).sqrt()) for j in range(6)]
assert all(l>0 for l,w in layers)
length=sum(l*w for l,w in layers)
def bound(t,rank,mixed):
    target=(a(rank)/2 if mixed else a(1))*a.pi()
    assert abs(t*length-target)+R.log()/4<a.pi()/2
    u,p=(a(1),a(0)) if mixed else (a(0),a(1))
    for l,w in layers:
        sn,cs=(t*l*w).sin_cos()
        u,p=cs*u+sn*p/w,cs*p-sn*u*w
    # u>0 before the first DD zero or before mixed roots of rank 1 mod 4.
    return u*((-1)**((rank-1)//2) if mixed else 1)
cc0=a('2.6671518526725597')
tol=a('1e-12')
assert bound(cc0-tol,0,False)>0 and bound(cc0+tol,0,False)<0
cc=cc0+a(0,tol)
lo=a('8.96e-10')
hi=a('8.99e-10')
for n in (5,7,11,13,23,25):
    left=bound(cc*n*(v-hi),n,True)
    right=bound(cc*n*(v-lo),n,True)
    assert left>0 and right<0,(n,left,right)
    print(n,left.lower().str(10),right.upper().str(10))
# Compute exact integral of the piecewise affine primitive squared.
sites=[(cc*x,D*m) for x,m in zip(pos,mass)]+[(X[k+1],-D*z[4+k]) for k in range(4)]
sites.sort(key=lambda pair:float(pair[0].mid()))
L,H=a('.358'),a('.973')
pts=[L]+[x for x,_ in sites]+[H]
assert all(x<y for x,y in zip(pts,pts[1:]))
def prim(x):
    return sum(m*(x-p) for p,m in sites if p<x)
e=prim(H)
s2=a(0)
for l,r in zip(pts,pts[1:]):
    reset=e if (l+r)/2>X[4] else a(0)
    u=prim(l)-reset
    w=prim(r)-reset
    s2+=(r-l)*(u*u+u*w+w*w)/3
d=(s2+(e/a('3.5'))**2).sqrt()
assert a('3.0009e-5')<d<a('3.0011e-5')
assert a('.147')/113**4>hi>lo>a('.147')/114**4
print('d',d,'113 allowance',a('.147')/113**4)
print('PASS 50 through 113 fail the strict upper certificate. Six-test score only.')
