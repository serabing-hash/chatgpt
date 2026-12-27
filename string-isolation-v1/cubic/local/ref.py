import sys,os
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(os.environ['TUBES']).resolve()))
from query import A,pi,ball,ctx,Z,block,RADIUS,evalps,ranks
ctx.prec=100
if not __debug__:raise ValueError('enable assertions')
def low(x):return x.lower()
def top(x):return x.upper()
def fl(x,m):return int((x*m).lower().floor().unique_fmpz())
def ce(x,m):return -fl(-x,m)
def enc(x,m):return [fl(x,m),ce(x,m)]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
from query import S
def temp(k,i,left,div,u0):
 c,h,p=block(k,i)
 u=(2*left+1-div+S([u0,A(1)]))/div
 D=c+u*h;R=1+D;
 z=[v+ball*RADIUS for v in evalps(p,u)]
 pos,m,q=z[:4],z[4:8],z[8:14]
 assert k==2
 r=[1+D*sum(m[:i]) for i in range(4)]+[R]
 w=[a.sqrt() for a in r]
 l=[b-a for a,b in zip([Z]+pos,pos+[A(1)])]
 length=dot(l,w);c=(pi-D*z[14])/length
 v=(pi/2-D*z[15])/(pi-D*z[14]);t=[n*v for n in ranks[k]]
 assert ranks[k]==[5,7,11,13,23,25] or list(ranks[k])==[5,7,11,13,23,25]
 X=[S([A(1)])]*6;Y=[S([Z])]*6;N=[S([Z])]*6;data=[]
 b=S([Z])
 for j in range(5):
    a=(w[j]*b.sin()/b.cos()).atan()
    b1=a+w[j]*c*l[j] if j<4 else S([pi])
    assert b1[0]>a[0] and (j==4 or b1[0]<pi/2)
    data.append((a,b1,X,Y))
    N=[n+l[j]*(r[j]*x*x+y*y) for n,x,y in zip(N,X,Y)]
    if j==4:break
    sc=[(f*(b1-a)).sin_cos() for f in t]
    X,Y=zip(*[(x*C-y*S/w[j],x*w[j]*S+y*C) for (S,C),x,y in zip(sc,X,Y)])
    b=(b1.sin()/(w[j]*b1.cos())).atan()
    assert 0<b[0]<pi/2
 omega=[x/y for x,y in zip(q,N)]
 omega=[x/sum(omega) for x in omega]
 return D,r,w,t,omega,data
def prepare(k,i,left=0,div=1):
 ctx.cap=5
 def join(a,b):
    if isinstance(a,S):
        assert a.prec>=5 and b.prec>=5
        return a[0]+ball*(sum(abs(a[j]) for j in range(1,4))+abs(b[4]))
    return [join(x,y) for x,y in zip(a,b)]
 D,r,w,t,q,data=join(temp(k,i,left,div,Z),temp(k,i,left,div,ball))
 assert all(x>0 for a,x in enumerate(q) if a!=3)
 return top(D),1+top(D),r,w,t,q,data

