"""Full-string counts using interval arithmetic at the sharper comparison points.
No invocation of Lean or the midpoint phase code."""
import sys
import enclosures as ed
from flint import arb,ctx
ctx.prec=2048
def isolate(mesh,j):
 # Rational endpoints with non-dyadic offsets keep the probe away from exact roots.
 a,b=arb(1)/37,arb(201)/37
 assert ed.count(mesh,a)<j<=ed.count(mesh,b)
 for _ in range(130):
  t=(a+b)/2
  if ed.count(mesh,t)>=j:b=t
  else:a=t
 assert b-a<arb(1)/2**126
 return a,b
checks=0
for den in (128,256,4096,65536):
 s=(arb(1)/den).sqrt()
 for m in (2,3,4,5,6,7,8,9,12,13):
  r=(m+1)//2
  n=r-m%2
  lo,hi,L,e=ed.meshes(m,s)
  tau=e/2
  q=s**6
  orig=[((s**2 if i==r else arb(1))/q**i,q**i) for i in range(n+1)]
  orig=orig+orig[::-1]
  for j in [1,m,m+1,2*m+1]:
   a,b=isolate(orig,j)
   assert ed.count(lo,a/(1-tau))>=j,(den,m,j,'moved')
   assert ed.count(hi,b/(1+tau).sqrt())<j,(den,m,j,'upper')
   if m==3 and j in [1,3]:
    expected=1+(-1 if j==1 else 1)*2/arb.pi()*q.sqrt().atan()
    assert a<expected<b
   checks+=1
  M=(1+tau*q**(2*n))/q**(2*n)
  k=3 if m%2 else 2
  Y=M**(-arb(1)/(4*n if m%2 else 6*n))
  assert Y<s**k<2*Y
  print(den,m,'PASS',flush=True)
 v=2/arb.pi()*(s**3).atan()
 residual=4/arb.pi()-(2*v/(1+v))/s**3
 assert 0<residual<2*s**3
 print('deficit constant error',den,residual.str(12),flush=True)
print('TARGET PASS',checks,'rank checks',ed.calls,'matrix calls')
