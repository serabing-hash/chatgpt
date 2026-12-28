"""Independent exact affine checks and a tridiagonal inertia cross-check.
Lengths in units pi/2, so common energy/mass factors cancel."""
from fractions import Fraction as F
from pathlib import Path
import sys
import enclosures as old
from flint import arb,ctx
ctx.prec=1536
def ball(x):return arb(x.numerator)/x.denominator
def mirror(l):return l+l[::-1]
def mesh(s,m):
 n=m//2
 r=(m+1)//2
 q=s**6
 w=[q**i for i in range(n+1)]
 tau=(s**2/(4*r) if m%2==0 else s**3/4)/16
 lens=[1/x for x in w]
 if m%2==0:lens[-1]*=s*s
 off=[F(0)]+[tau*x for x in lens[:-1]]+[F(0)]
 new=[x+off[i]-off[i+1] for i,x in enumerate(lens)]
 assert min(lens)>0 and sum(lens)==sum(new)
 assert all(1-tau<=b/a<=1+tau for a,b in zip(lens,new))
 nom=mirror(list(zip(lens,[v*v for v in w])))
 lo=mirror(list(zip(new,[v*v for v in w])))
 hi=[(x,R+tau*w[-1]**2) for x,R in nom]
 assert all(R<=U<=(1+tau)*R for (_,R),(_,U) in zip(nom,hi))
 return nom,lo,hi,tau
def test_path(nom,lo,tau,k):
 # Independent broken linear test with an interior vertex at 2/5 in each cell.
 z=[F(0)]+[F((i**2+k*i+2*k)%23-11,17) for i in range(1,2*len(nom))]+[F(0)]
 E=M=A=B=F(0)
 for i,((L,R),(H,V)) in enumerate(zip(nom,lo)):
  assert R==V
  for j,p in enumerate([F(2,5),F(3,5)]):
   a,b=z[2*i+j:2*i+j+2]; x=L*p; y=H*p
   e=(b-a)**2/x; mass=R*x*(a*a+a*b+b*b)/3
   et=((b-a)/y)**2*y
   mt=V*y*(a*a+4*((a+b)/2)**2+b*b)/6
   assert et==e*L/H and mt==mass*H/L
   assert ((b-a)/y)*(y/x)==(b-a)/x
   E+=e;M+=mass;A+=et;B+=mt
 assert M>0 and B>0 and E/M/(1+tau)**2<=A/B<=E/M/(1-tau)**2
def inertia(mesh,t):
 # Each fixed-end interior cell contributes floor(t*w*length/pi).
 # Eliminate the remaining node values in the symmetric interface form.
 count=0;diag=[];edge=[]
 for length,w in mesh:
  u=t*w*length/2
  k=u.floor().unique_fmpz()
  assert k is not None and u-k>0
  count+=int(k)
  sn,cs=u.sin_cos_pi()
  diag.append(w*cs/sn)
  edge.append(w/sn)
 pivot=None
 for i in range(len(mesh)-1):
  a=diag[i]+diag[i+1]
  pivot=a if pivot is None else a-edge[i]**2/pivot
  assert pivot>0 or pivot<0
  count+=int(pivot<0)
 return count
paths=checks=0
for den in [12,16,32,64]:
 s=F(1,den)
 for m in [1,2,3,4,5,6,7,8,9,15,16]:
  nom,lo,hi,tau=mesh(s,m)
  if m==1:
   # No jump. Exclude this diagnostic from the prescribed m>=2 family.
   continue
  for k in range(1,9):
   test_path(nom,lo,tau,k);paths+=1
  for model in (nom,lo,hi):
   data=[(ball(L),ball(R).sqrt()) for L,R in model]
   for k in [0,1,4,17,1003,10000007]:
    for off in [F(3,7),1-s**3/F(11),1+s**3/F(7),2-s**2/F(5)]:
     t=ball(2*k+off)
     x=inertia(data,t);y=old.count(data,t)
     assert x==y,(den,m,k,off,x,y)
     checks+=1
  print(den,m,paths,checks,flush=True)
assert paths==320 and checks==2880
print('PASS',paths,'exact rational trials and',checks,'inertia vs full matrix counts')
