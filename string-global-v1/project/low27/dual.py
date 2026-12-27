"""Physical first-variation and contact bounds, uniformly for 0<D<=.001."""
from design import *
from itertools import product
# Select the three columns to solve on. Their signs and all inequalities are checked.
patterns=[
 ((1,3,4),None,0),
 ((0,2,3),5,'-.235'),
 ((0,1,3),4,'-.54'),
 ((0,2,3),4,'-.251'),
 ((0,1,2),5,'-.037'),
 ((0,1,2),5,'-.094'),
 ((0,1,3),4,'-.248'),
 ((0,1,2),5,'-.145')]
def states(z,d):
    s,p,q=z[:4],z[4:8],z[8:14]
    score,eta=z[14:]
    c=-d*eta+pi
    v=(d*score/(4*pi)).exp()/2
    w=[(1+d*sum(p[:i])).sqrt() for i in range(4,-1,-1)]
    x=[A(0)]+[1-y for y in s[::-1]]+[A(1)]
    ts=[c]+[c*v*n for n in ranks]
    cols=[]
    for t in ts:
        u,m=S([0]),S([1])
        mass=S([0]); area=S([0]); rows=[]
        for i,y in enumerate(w):
            L=x[i+1]-x[i];b=t*y;Y=m/y
            sn,cs=(b*L).sin_cos()
            a=(u*u+Y*Y)*L/2+(u*u-Y*Y)*sn*cs/(2*b)+u*Y*sn*sn/b
            u,m=u*cs+Y*sn,m*cs-u*y*sn
            mass+=a*y*y
            area+=a
            if i<4:rows.append((area,u,m))
        vals=[]
        for i,(a,u,m) in enumerate(rows[::-1]):
            vals.append(2*pi*a/mass)
            for sign in [-1,1]:
                y=w[3-i+int(sign<0)]
                b=t*y
                v=-sign*m/y
                vals.extend([b,u*u/mass,(v*v-u*u)/mass,u*v/mass])
        cols+=vals
    M=[cols[i]-cols[36*k+i] for i in [0,9,18,27] for k in range(1,7)]
    return M+cols
def state_bounds(co,a,b):
    def get(x):
        d=S([x,1])
        z=[sum(d**i*y for i,y in enumerate(col))+A(0,'1e-12') for col in zip(*co)]
        cols=states(z,d)
        M0=[cols[6*i:6*i+6] for i in range(4)]
        rows=[[v-u for u,v in zip(y,z0)] for y,z0 in zip(M0,M0[1:])]
        gaps=[y-x for x,y in zip(z,z[1:4])]
        def det(x,y,t):return x[0]*(y[1]*t[2]-y[2]*t[1])-x[1]*(y[0]*t[2]-y[2]*t[0])+x[2]*(y[0]*t[1]-y[1]*t[0])
        for signs,(idx,k,r) in zip(product([-1,1],repeat=3),patterns):
            col=[S([0]) for _ in range(6)]
            if k is not None:col[k]=S([A(r)])
            L=[[row[i] for row in rows] for i in idx]
            B=[f*g-sum(y*c for y,c in zip(row,col)) for f,g,row in zip(signs,gaps,rows)]
            for j,i in enumerate(idx):
                lhs=L.copy();lhs[j]=B
                col[i]=det(*lhs)
            cols.extend([v if i in idx else v*det(*L) for i,v in enumerate(col)])
            cols.append(det(*L))
        return cols
    mid=(a+b)/2;dom=a.union(b)
    lo,hi=get(mid),get(dom)
    def bound(x,y):
        y0=y[5]
        for i in reversed(range(5)):y0=y0*(dom-mid)+x[i]
        return y0
    items=[bound(x,y) for x,y in zip(lo,hi)]
    Z=[sum(dom**i*y for i,y in enumerate(col))+A(0,'1e-12') for col in zip(*co)]
    assert all(abs(items[282+7*i])>0 for i in range(8))
    V=[[items[276+7*i+j]/items[282+7*i] for j in range(6)] for i in range(8)]
    assert all(v<=0 for y in V for v in y), V
    return Z,V,items[24:276]
def piece(y,h):
    b,g,a,c=y
    u=b*h
    if u<A('.05'):
        f=b*u*(1-A(1)/5*u**2).union(A(1))/3
        d=b*(1-u**2/3).union(A(1))
    else:
        sn,cs=u.sin_cos()
        f=(1-sn*cs/u)/(2*h)
        d=sn**2/(u*h)
    return g,a*f+c*d
def test(Z,cols,V,show=False):
    C=A('5.29')
    q=Z[8:14]
    cnt=0
    for i,x in enumerate(Z[:4]):
      for side in [-1,1]:
        lim=(x if i==0 else (x-Z[i-1])/2) if side<0 else (1-x if i==3 else (Z[i+1]-x)/2)
        m=i*9+1+4*int(side>0)
        y=[cols[36*k+m:36*k+m+4] for k in range(7)]
        assert all(0<b<40 and abs(a)<4 and abs(c)<4 for b,g,a,c in y)
        poly=[]
        for b,g,a,c in y:
            t=A(1)
            row=[]
            for k in range(1,41):
                t*=2*b/(k+1)
                row.append(t*(c*(-1)**(k//2) if k%2 else a/2*(-1)**(k//2+1)))
            poly.append(row)
        poly0=[side*2*pi*(v-sum(p*t for p,t in zip(q,w))) for v,*w in zip(*poly)]
        def check(l,r,depth=0):
            h=l.union(r)
            (g0,t0),*w=[piece(b,h) for b in y]
            P=[-side*2*pi*(g0-g+h*(t0-t)) for g,t in w]
            delta=side*2*pi*sum(p*(t0-t) for p,(_,t) in zip(q,w))
            if r<=A(1)/16:
                delta=A(0)
                for term in reversed(poly0):
                    delta=delta*h+term
                delta+=A(0,'1e-14')
            if delta>A('.09'):
                c=C*delta.sqrt()
                if all(1-sum(a*p for a,p in zip(v,P))<c for v in V):
                    return 1
            if depth>=27:raise ValueError((i,side,h,delta,[1-sum(a*p for a,p in zip(v,P)) for v in V]))
            m=(l+r)/2
            return check(l,m,depth+1)+check(m,r,depth+1)
        n=check(A(0),lim.upper())
        if show: print(i,side,n)
        cnt+=n
    return cnt
def run(co,D,n):

    total=0
    for j in range(n):
        Z,V,cols=state_bounds(co,D*j/n,D*(j+1)/n)
        m=test(Z,cols,V)
        total+=m
        assert sum(x*y for x,y in zip(ranks,Z[8:14]))<A('7.6')
        assert all(sum(abs(u-a)*p for u,p in zip(Z[:4],Z[4:8]))<A('.11') for a in Z[:4])
        assert all(sum(-x*(y+2) for x,y in zip(row,ranks))<84 and -sum(row)<9 for row in V), V
        for i in range(4):
            U=[-2*pi*(cols[9*i+2]-cols[36*l+9*i+2]) for l in range(1,7)]
            assert max(abs(sum(a*b for a,b in zip(row,U))).upper() for row in V)<A('3.5')
    print("PASS closed D intervals",n,"distance intervals",total,"eight signs each")
    print("PASS curvature gap, contact transport, coefficients, signs and site derivatives")
if __name__=='__main__':
    co,B,a=predictor(6)
    box=certificate(co,B,a,'.001','1e-12',10)
    verify_spectrum(box,'.001',co)
    run(co,A('.001'),160)
