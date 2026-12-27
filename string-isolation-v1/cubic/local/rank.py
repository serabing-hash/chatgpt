from ref import *
from itertools import combinations
from flint import arb_mat
def check():
 _,_,r,w,t,q,data=prepare(2,63,999999,1000000)
 cols=[]
 for j in range(1,5):
    a,b,X,Y=data[j];W=w[j]
    B=a.sin()**2/(r[j]*a.cos()**2+a.sin()**2)
    cols.append([x*x-B*(x*x+y*y) for x,y in zip(X,Y)])
    if j==4:break
    z=b-a
    def one(f,x,y):
        m=x*x+y*y/r[j]
        u=x*x-y*y/r[j]
        v=2*x*y/W
        return ((u*(2*f*z).sin()+v*((2*f*z).cos()-1))/(2*f)+m*((2*b).sin()-(2*a).sin())/2)/(2*W)
    cols.append([one(f,x,y) for f,x,y in zip(t,X,Y)])
 c=(0,1,2,4,6)
 v=arb_mat([cols[i][:-1] for i in c]).det()
 assert v < -A('.00011')
 from query import block
 a,h,_=block(2,63)
 assert a+h-2*h/1000000<A('.4311212175251744966839')<A('.431121217525174496684')<a+h
 print('PASS site columns 1,2,3,4 and level 1, interleaved, determinant',v)
check()
