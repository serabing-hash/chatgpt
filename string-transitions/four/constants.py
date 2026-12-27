"""Check the event, the binary64 input enclosures and the margins between the proofs."""
from local import *
if not __debug__: raise RuntimeError('assertions required')
for z,y in [(T,.08961455131258639),(v,.5122806506121772578),(pi/2,3.141592653589793/2),((pi-pi/(2*v))/T,.84039751845322819)]:
 assert abs(z-a(y))<abs(z)*a('1.3e-16')
X=[.370009904913442432,.2388750418556421,.3775744299083243,.420677767121153725,.67912448195224663,.7508464620446553,.9452732850242681]
assert all(abs(a(x)-r)<a('6e-17') for x,r in zip(X,ref))
print('input padding and event anchor PASS')
assert abs((4*T).exp()-a('1.431121217525174496683918'))<a('2e-23')
assert T>a('.08961') and v>a('.51228')
Et=(2*a('.089615')).exp();w=a('.51228')
assert Et<a('1.197') and 2*a('.089615')*Et<a('.22')
assert 1/(4*a('1.431'))<a('.175')
assert a('.40279')*2<pi/2 and (a('.40279')*2).sin()/Et>Et/(5*w)
Ct=a('.175')*Et*(1+1/(5*w))
Cw=pi/(2*w**2)+a('.22')/w+a('.089615')/(5*w**2)
print('phase perturbation constants', (Ct/T).str(10),((Ct+Cw*a('.025'))/T).str(10))
assert Ct/T<a('3.30') and (Ct+Cw*a('.025'))/T<a('5.2')
assert a('1.43112121752518')>(4*T).exp() and a('1.43112121752527')<(4*T).exp()+a('1e-13')
assert a('.3255')+a('.1935')+a('.3605')<1 and a('.0145')>a('.02')*a('.481') and a('.0335')>a('.06')*a('.481')
r=1-a('.1935')-a('.3605');s=1-a('.3255')-a('.3605')
assert r<a('.447') and s<a('.315')
B=a('86.5786 +/- .0001')*a('3.9905 +/- .0006')**2/1440
b=a('.0622264 +/- .0000002')
print('coefficient of Delta^5 / r^4',(B*b**5).str(8))
print('PASS')
