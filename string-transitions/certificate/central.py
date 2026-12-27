"""Global exclusion of arbitrary central transitions, at the exact third event."""
from fixed import a,pi,T,v,J,Y,P,M,here
from itertools import combinations_with_replacement as comb
if not __debug__:raise RuntimeError('Do not disable assertions')
tab=[list(map(int,s.split())) for s in (here/'innerq.txt').read_text().splitlines()]
assert len(tab)==14 and all(len(l)==6 and min(l)>=0 and sum(l)>0 for l in tab)
dual=[[(k,a(u)/sum(l)) for k,u in enumerate(l) if u] for l in tab]
p1,p4,mid,left=[a(i)/1000 for i in (325,193,360,122)]
assert P[0]>p1 and P[3]>p4 and P[1]+P[2]>mid
assert a('.3778')<Y[0]<a('.47258') and a('.8658')<Y[3]<a('1.02858')
assert a('.5198')<Y[1]<Y[2]<a('.86458')
def mass(N=9):
   err=M*(1+1/(5*v))*((mid+2*left)/N)**2
   freq=[a(1)]+[n*v for n in J]
   sc=[[(t*y).sin_cos() for y in Y] for t in freq]
   def grad(k,p):
      d=a(0); h=[]
      for (s,c),l in zip(sc[k],p):
         b=l if k==0 else 1/l
         ss,cc=d.sin_cos()
         sn,co=s*cc+c*ss,c*cc-s*ss
         U=b/(co**2+(b*sn)**2)
         h.append((2*sn*co,U))
         d+=((b-1)*sn*co/(co**2+b*sn**2)).atan()
      z=a(1);g=[]
      for si,u in h[::-1]:
         z*=u;g.append(z*si)
      return g[::-1]
   best=a(1);count=0
   for m in range(N+1):
      for i,j,k in comb(range(N+1),3):
         vals=[p1+left*i/N,(mid*m+left*(j-i))/N,(mid*(N-m)+left*(k-j))/N,p4+left*(N-k)/N]
         p=[(2*T*x).exp() for x in vals]
         d=grad(0,p)
         G=[[x+y/freq[r] for x,y in zip(d,grad(r,p))] for r in range(1,7)]
         for mask,q in enumerate(dual,1):
            g=[sum(w*G[n][r] for n,w in q) for r in range(4)]
            gap=min(x.lower() for i,x in enumerate(g) if mask>>i&1)-max(x.upper() for i,x in enumerate(g) if not(mask>>i&1))
            assert gap>err+a('.002')
            best=min(best,gap-err)
         count+=1
   print('Mass vertices',count,'net margin',best.str(10))
def slope(N=48,L=64):
   u=a('.715')
   b=a('.02')
   assert Y[1]<u<Y[2]
   zgrid=[Y[0],Y[3]]+[Y[1]+(Y[2]-Y[1])*(2*j+1)/(2*L) for j in range(L)]
   errmax=a(0);bound=a(2)
   tmax=25*v
   err=4*(1+tmax)*((1+2*T)*max(u-Y[1],Y[2]-u)/(4*N)+2*T*(Y[2]-Y[1])/(2*L))
   re=2*a('.05523')
   print('Interpolation error',err.str(10),'remainder',re.str(10))
   def tr(x):return [(2*x).sin_cos()]+[(2*n*v*x).sin_cos() for n in J]
   def F(x,X,z,Z):
      if x<z: H=[s*c for (s,_),(_,c) in zip(X,Z)]
      elif z<x:H=[s*c for (s,_),(_,c) in zip(Z,X)]
      else:raise ArithmeticError('overlap')
      return [X[0][0]+X[k][0]/(n*v)+2*T*(H[0]-H[k]/(n*v)) for k,n in enumerate(J,1)]
   Zgrid=[tr(z) for z in zgrid]
   for y in Y[1:3]:
      A=tr(y)
      atY=[F(y,A,z,Z) for z,Z in zip(zgrid,Zgrid)]
      for i in range(N):
         x=y+(u-y)*(2*i+1)/(2*N)
         X=tr(x)
         diff=[[ (d-e)/abs(x-y) for d,e in zip(F(x,X,z,Z),prior)] for z,Z,prior in zip(zgrid,Zgrid,atY)]
         for row,q in enumerate(dual):
            g=[sum(c*G[k] for k,c in q) for G in diff]
            val=p1*g[0]+p4*g[1]+mid*max(xi.upper() for xi in g[2:])+left*max(xi.upper() for xi in g)+err+re
            assert val < -b,(row,i,val)
            bound=min(bound,-val)
   print('Net angular slope margin',bound.str(10))
if __name__=='__main__':
   mass();slope();print('PASS subject to the three proved window masses and the relocation remainder')
