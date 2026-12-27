import sys
if not __debug__:raise RuntimeError('enable assertions')
if len(sys.argv)!=2:raise SystemExit("Pass the validated tubes directory or run the release launcher.")
sys.path.insert(0,sys.argv[1])
from query import *
mn=A(1)
for i in range(pieces[2]):
 c,h,r=block(2,i)
 if c+h<A('.3383'): continue
 for j in range(96):
    u=-1+(2*j+1+ball)/96
    D=c+h*u
    if D< A('.3383'): continue
    v,q=scores(*[evalp(row,u)+RADIUS*ball for row in r[14:]],D)
    g=A('.84342')-A('.034')*D.log1p()/4
    assert v>A('.5099') and q>g
    mn=mn.min(q-g)
print('PASS',mn.lower())
a=A('.0728');b=A('.0898')
assert A('1.3383').log()/4>a and A('1.43113').log()/4<b
assert A.pi()/2/(A.pi()-b*A('.847'))<A('.5125')
assert A.pi()/2/(A.pi()-a*A('.847'))>A('.506')
assert (2*b).exp()-1<A('.197') and 1-b/b.sinh()<A('.00135')
assert (A('1.026').tan()*(2*b).exp()).atan()-A('.847')*b>A('1.026')
assert A('.84342')-A('.034')*b>A('.84')
assert A('.84')-A(1)/A('12.5')>A('.75')
print('PASS constants')
