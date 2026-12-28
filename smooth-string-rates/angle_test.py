"""Independent midpoint test, no imports from the release.
Units of pi. Compare the lifted angle to j/2 directly, without counting sign flips."""
from flint import arb, ctx
ctx.prec=1536
pi=arb.pi()
def target(m,j):
 p=2*((m+1)//2)
 return 2*((j+p-1)//p)-1+int(m%2==1 and j%p==0)
def make(m,s):
 r=(m+1)//2
 q=s**6
 width=3*s**3 if m%2 else s**2
 loss=s**3/4 if m%2 else s**2/(4*r)
 tau=loss/16
 n=r-(m%2)
 weights=[q**i for i in range(n+1)]
 spans=[1/w for w in weights]
 if not m%2:spans[-1]*=s*s
 # Slide interfaces and then merge adjacent equal levels.
 shift=[arb(0)]+[tau*x for x in spans[:-1]]+[arb(0)]
 small=[(w,x+shift[i]-shift[i+1]) for i,(w,x) in enumerate(zip(weights,spans))]
 large=[((w*w+tau*weights[-1]**2).sqrt(),x) for w,x in zip(weights,spans)]
 return small,large,width,loss
def midpoint(mesh,t):
 angle=arb(0)
 prev=None
 for w,dx in mesh:
  assert dx>0 and w>0
  if prev is not None:
   # Reduce to the interval (-1/2,1/2) and operate directly on the slope.
   k=(angle+arb(1)/2).floor().unique_fmpz()
   if k is None: raise ArithmeticError('axis ambiguity')
   angle=arb(k)+((w/prev)*(angle-k).tan_pi()).atan()/pi
  angle+=t*dx*w/2
  prev=w
 return angle*2
def main():
 tests=gaps=0
 # Include equality at 128*s^2=1 and the original cases
 for den in [128,256,1024,4096]:
  s=(arb(1)/den).sqrt()
  for m in [2,3,4,5,6,7,8,9,15,16]:
   p=m+m%2
   small,large,d,L=make(m,s)
   cut=den//4 if m%2==0 else int((1/(4*d)).floor().unique_fmpz())
   js={1,m,m+1}
   for k in (0,1,cut-1,cut,cut+1,1000013,1000000007):
    js.update([p*k+1,p*k+m,p*(k+1)])
   eps=arb(1)/2**140
   for j in sorted(js):
    u=target(m,j)
    assert midpoint(large,(1-7*d)*u+eps)<j,(den,m,j,'left')
    assert midpoint(small,(1+7*d)*u-eps)>j,(den,m,j,'right')
    tests+=1
   j=1 if m%2 else p*1000000007
   assert midpoint(large,1-L/4+eps)<m
   assert midpoint(small,(1-L/2)*(1-L/4)*target(m,j)-eps)>j
   gaps+=1
   print('s^2=1/'+str(den),m,len(js),max(js),j,flush=True)
 assert tests==700 and gaps==40
 print('ANGLE PASS',tests,gaps)
if __name__=='__main__':main()
