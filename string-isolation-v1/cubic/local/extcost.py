from ref import *
def exterior(i,o,d):
 _,_,r,w,t,q,data=prepare(2,i,o,d)
 for j in [0,4]:
    a,b,X,Y=data[j]
    h=1 if j==4 else -1
    if j==0:X,Y=data[1][2:]
    W=w[j];origin=a if j==4 else b
    amp=[x*x+y*y/r[j] for x,y in zip(X,Y)]
    n=400 if j==0 else 2000
    step=(b-a)/n
    v=p=Z
    for k in range(n):
        z=h*step*(2*k+1+ball)/2
        sn,cs=(2*(origin+z)).sin_cos()
        cur=Z;kern=Z
        for f,x,y,m,l in zip(t,X,Y,amp,q):
            s,c=(2*f*z).sin_cos()
            u=x*x-y*y/r[j];v1=2*x*y/W
            cur+=l*(f*(u*s+v1*c)+m*sn)/W
            kern+=-h*l*(u*c-v1*s+m*cs)/(2*W)
        # C''=cur, C'=kern
        if k==0:assert cur>A('.02'),(j,k,cur)
        else:
            assert p+step*(v*Z.union(1)+step*cur*Z.union(1)/2)>A('.005')*((k+1)*step)**2,(j,k,p,v)
        p=(p+v*step+step*step*cur/2).intersection(p+step*kern)
        v=(v+step*cur).intersection(kern)
if __name__=='__main__':
 from multiprocessing import Pool
 with Pool(4) as pool:pool.starmap(exterior,[(i,h,2) for i in range(28,64) for h in range(2)])
 print("PASS 72 exterior certificates")
