"""Fixed reverse-optical sites. Verify a uniform mass-loss modulus by Arb bounds."""
from pathlib import Path
from flint import arb as a,ctx
if not __debug__:raise RuntimeError('Do not disable assertions')
ctx.prec=128
J=[5,7,11,13,23,25]
pi=a.pi()
here=Path(__file__).resolve().parent
# The preceding events.py verifies these exact branch coordinates in boxes with radius <1e-24.
seed=[a(x)+a(0,a('1e-24')) for x in (here/'seeds.txt').read_text().splitlines()[2].split()]
D=seed[-1]; R=1+D; T=R.log()/4
v=(D*seed[-3]/(4*pi)).exp()/2
c=pi-D*seed[-2]
s=[a(0)]+seed[:4]
W=[(1+D*sum(seed[4:4+i])).sqrt() for i in range(5)]
Y=[c*sum((s[k+1]-s[k])*W[k] for k in range(j+1)) for j in range(4)]
P=[(W[j+1]/W[j]).log()/(2*T) for j in range(4)]
assert Y[0]>0 and Y[-1]<pi-T and all(x<y for x,y in zip(Y,Y[1:]))
assert all(x>0 for x in P) and sum(P).contains(1)
ET=(2*T).exp()
M=T*T*(ET+3*ET**2+2*ET**3)
K=v*T/((pi+T)*ET)
def rows():
   q=[list(map(int,s.split())) for s in (here/'dual.txt').read_text().splitlines()]
   assert len(q)==15 and all(len(r)==6 and min(r)>=0 and sum(r)>0 for r in q)
   return [[(j,a(x)/sum(r)) for j,x in enumerate(r) if x] for r in q]
def check(N=18):
   from itertools import combinations_with_replacement as comb
   dual=rows()
   print('Grid denominator',N,'R',R.str(22),'v',v.str(22))
   print('Y',*(x.str(18) for x in Y));print('P',*(x.str(18) for x in P))
   print('Phase coefficient',K.str(16),'third derivative bound',M.str(16))
   # J_i/T = partial derivative of arg B / T.
   freq=[a(1)]+[n*v for n in J]
   sc=[[(t*y).sin_cos() for y in Y] for t in freq]
   exp=[(2*T*j/N).exp() for j in range(N+1)]
   def gradient(k,idx):
      d=a(0); tab=[]
      for (ss,cc),r in zip(sc[k],idx):
         h=exp[r] if k==0 else 1/exp[r]
         ds,dc=d.sin_cos()
         sn,co=ss*dc+cc*ds,cc*dc-ss*ds
         U=h/(co**2+(h*sn)**2)
         tab.append((2*sn*co,U))
         d+=((h-1)*sn*co/(co**2+h*sn**2)).atan()
      z=a(1);g=[]
      for b,u in tab[::-1]:
         z*=u
         g.append(z*b)
      return g[::-1]
   safety=2*M*(1+1/(5*v))/N**2
   margin=a('.01')
   slack=a('.41')
   print('Interpolation allowance per component',safety.str(12))
   count=0
   best=a(1000); pos=a(1000)
   for i,j,k,l in comb(range(N+1),4):
      idx=[i,j-i,k-j,l-k]
      ground=gradient(0,idx)
      G=[[x+y/freq[r] for x,y in zip(ground,gradient(r,idx))] for r in range(1,7)]
      lower=min(x.lower() for row in G for x in row)
      pos=min(pos,lower)
      assert lower>slack+safety
      for mask,q in enumerate(dual,1):
         d=[sum(w*G[n][r] for n,w in q) for r in range(4)]
         hi=[x for r,x in enumerate(d) if (mask>>r)&1]
         lo=[x for r,x in enumerate(d) if not (mask>>r)&1]
         if lo:
            delta=min(x.lower() for x in hi)-max(x.upper() for x in lo)
            assert delta>margin+2*safety,(mask,idx,delta)
            best=min(best,delta)
      count+=1
   assert count==(N+1)*(N+2)*(N+3)*(N+4)//24
   print('Vertices',count,'certified minimum separation >', (best-2*safety).str(12))
   print('Certified minimum component >',(pos-safety).str(12))
   assert K*margin>a('.000117') and K*(slack-margin)>a('.00470')
   print('PASS')
if __name__=='__main__':check()
