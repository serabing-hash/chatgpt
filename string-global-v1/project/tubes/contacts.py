"""Uniform strict contact gap for all three stationary branches."""
from ranks import *
from multiprocessing import Pool
def data(z,k,D):
    s,p,q=z[:4],z[4:8],z[8:14]
    T,B=z[14:]
    O=s[0]*0
    levels=[1+D*sum(p[:i],O) for i in range(4,-1,-1)]
    w=[e.sqrt() for e in levels]
    lengths=[1-s[3],s[3]-s[2],s[2]-s[1],s[1]-s[0],s[0]]
    L=sum(a*b for a,b in zip(lengths,w))
    vals=[]
    for l,n in enumerate([0]+ranks[k]):
        if k==1 and n==13:continue
        t=(n*(pi/2-D*B) if l else pi-D*T)/L
        u,d=O,O+B1
        states,areas=[],[]
        for i,(rho,length) in enumerate(zip(levels,lengths)):
            y,b=d/w[i],t*w[i]
            sn,cs=(b*length).sin_cos()
            areas.append((u*u+y*y)*length/2+(u*u-y*y)*sn*cs/(2*b)+u*y*sn*sn/b)
            u,d=u*cs+y*sn,d*cs-u*w[i]*sn
            states.append((u,d))
        fac=(-q[l-1] if l else O+B1)/sum(a*r for a,r in zip(areas,levels))
        vals.append((fac,t,states))
    return vals,w,lengths
def curvature(dt,j):
    vals,w,lengths=dt
    return sum(4*pi*fac*t*st[j][0]*st[j][1] for fac,t,st in vals)
def wave(dt,j,direction):
    vals,w,lengths=dt
    target=j+int(direction==1)
    length=lengths[target]
    out=[]
    for fac,t,states in vals:
        u,d=states[j]
        y=d/w[target]
        a=direction*length*pi*fac*(u*u-y*y)
        b=2*length*pi*fac*u*y
        f=2*length*t*w[target]
        out.append((a,b,f))
    return out
def derivative_ok(k,i):
    c,h,p=block(k,i)
    ctx.cap=5
    terms=[]
    for center in [Z,ball]:
        u=S([center,B1])
        z=[J(evalp(row,u)+RADIUS*ball,[evalp([j*x for j,x in enumerate(row) if j],u)/h+ball*A('1e-8')]) for row in p]
        d=J(c+h*u,[S([B1])])
        val=curvature(data(z,k,d),1).d[0]
        terms.append(val)
    return enclose(*terms)
def enclose(a,b):
    assert a.prec>=ctx.cap and b.prec>=ctx.cap
    return a[0]+ball*sum(abs(x) for x in [*a.coeffs()[1:ctx.cap-1],b[ctx.cap-1]])
def jets(w,t):
    g0=g1=g2=g3=0
    for a,b,f in w:
        x=t*f
        s,c=x.sin_cos()
        z=-a*s+b*c
        y=a*c+b*s
        g0+=(a*(s-x)+b*(B1-c))/f
        g1+=y-a
        g2+=f*z
        g3-=f*f*y
    return g0,g1,g2,g3
def cellcheck(k,i,order=4):
    c,h,p=block(k,i)
    ctx.cap=order+1
    states=[]
    for center in [Z,ball]:
        u=S([center,B1])
        states.append(data([a+RADIUS*ball for a in evalps(p,u)],k,c+h*u))
    counts=[]; maxdepth=0
    for j in range(4):
        curvature0=enclose(*(curvature(dt,j) for dt in states))
        if k==2 and i==pieces[k]-1 and j==1:
            assert A('.67')<derivative_ok(k,i)<A('.69')
            ctx.cap=order+1
        else:assert curvature0<0,(k,i,j,'curvature',curvature0)
        for d in (-1,1):
            waves=[wave(dt,j,d) for dt in states]
            b4=Z
            for left,right in zip(*waves):
                a,b,f=[enclose(x,y) for x,y in zip(left,right)]
                b4+=(abs(a)+abs(b))*abs(f)**3
            limit=B1 if j==0 and d==-1 or j==3 and d==1 else B1/2
            count=0
            stack=[(0,0)]
            seen=0
            while stack:
                l,r=stack.pop()
                rad=limit/(2<<l)
                t=rad*(2*r+1)
                g0,g1,g2,g3=[enclose(a,b) for a,b in zip(*(jets(w,t) for w in waves))]
                if r==0:
                    ok=g2+abs(g3)*rad+b4*rad**2/2<0 or g3+b4*rad<0
                else:
                    ok=g0+rad*(abs(g1)+rad*(abs(g2)/2+rad*(abs(g3)/6+rad*b4/24)))<0
                if ok:
                    count+=1;maxdepth=max(l,maxdepth)
                    seen+=1<<(24-l)
                else:
                    assert l<24,(k,i,j,d,l,r,g0,g1,g2,g3,b4)
                    stack.extend([(l+1,2*r+1),(l+1,2*r)])
            assert seen==1<<24
            counts.append(count)
    return sum(counts),maxdepth
