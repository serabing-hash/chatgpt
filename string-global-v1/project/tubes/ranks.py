"""Cover, glue and rank inequalities for the validated polynomial tubes."""
from query import *
def event_glue():
    checks=0
    for k in range(3):
        for i in range(pieces[k]-1):
            c0,h0,p=block(k,i)
            c1,h1,q=block(k,i+1)
            assert abs(c0+h0-c1+h1)<A('1e-42')
            assert magn([a-b for a,b in zip(evalps(p,B1),evalps(q,-B1))])<RADIUS/10
            checks+=1
    for e,seed in enumerate(seeds):
        # The separate event certificate places the selected roots here.
        ev=[x+ball*A('1e-24') for x in seed]
        for k,i in ([(e,pieces[e]-1),(e+1,0)] if e<2 else [(2,pieces[2]-1)]):
            c,h,p=block(k,i)
            assert abs(ev[-1]-c)<h
            z=convert(ev,e)
            if e==0 and k==1:z=z[:10]+[z[11],Z]+z[12:]
            assert magn([a-b for a,b in zip(evalps(p,(ev[-1]-c)/h),z)])<RADIUS/10
            checks+=1
    return checks
def model(p,h,u,der=False):
    vals=[evalp(r,u)+RADIUS*ball for r in p]
    if der:
        # Error bounded separately using the implicit derivative.
        d=[evalp([j*x for j,x in enumerate(r) if j],u)/h+ball*A('1e-8') for r in p]
        return [S([x,y]) for x,y in zip(vals,d)]
    return vals
def indices(z,k,i,h,p,D):
    s,m,q=z[:4],z[4:8],z[8:14]
    T,B=z[14:]
    assert Z<s[0]<s[1]<s[2]<s[3]<1 and all(a>0 for a in m)
    assert A('.0045')<B<A('.005') and A('.15')<T<A('.25') and D<A('.432')
    assert (T+A('.25'))*A('.432')<pi/2
    assert (55*B+A('.25'))*A('.432')<pi/2
    assert 57*B>A('.25')
    for j,x in enumerate(q):
        if k==1 and j==3:continue
        if k==0 and i==pieces[k]-1 and j==2:
            assert model(p,h,ball,True)[10][1]<A('-.11')
        elif k==2 and i==0 and j==3:
            assert model(p,h,ball,True)[11][1]>A('.045')
        else:assert x>0
def loss(n,z,D):
    """(-1)^((n-1)/2) d_terminal / D via exact normalized jump corrections."""
    s,m=z[:4],z[4:8]
    B=z[15]
    w=[(1+D*sum(m[:i],s[0]*0)).sqrt() for i in range(4,-1,-1)]
    lengths=[1-s[3],s[3]-s[2],s[2]-s[1],s[1]-s[0],s[0]]
    opt=[a*b for a,b in zip(lengths,w)]
    t=n*(pi/2-D*B)/sum(opt)
    jump=[]
    for i in range(4):
        u=((t*sum(opt[:i+1])).sin()-D*sum(jump[j]*(t*sum(opt[j+1:i+1])).cos() for j in range(i)))/w[i]
        jump.append(m[3-i]*u/(w[i]+w[i+1]))
    return ss(n*B,D)+(1 if n%4==1 else -1)*sum(jump[i]*(t*sum(opt[i+1:])).sin() for i in range(4))
def verify_rank(k,i,n,c,h,p):
    # endpoint rank 9 and rank 13 on the interior five-rank branch
    der=(k==1 and ((i==0 and n==9) or (i==pieces[k]-1 and n==13)))
    stack=[(Z,B1,0)]
    good=0
    while stack:
        m,r,depth=stack.pop()
        u=m+r*ball
        z=model(p,h,u,der)
        d=c+h*u
        if der:
            slope=loss(n,z,S([d,B1]))[1]
            ok=slope>A('.30') if n==9 else slope<A('-.30')
        else:ok=loss(n,z,d)>0
        if ok:
            good+=1
        else:
            assert depth<20,(k,i,n,der,d,loss(n,z,d) if not der else slope)
            stack.extend([(m-r/2,r/2,depth+1),(m+r/2,r/2,depth+1)])
    return good
def rank_block(k,i):
    c,h,p=block(k,i)
    indices(model(p,h,ball),k,i,h,p,c+h*ball)
    return sum(verify_rank(k,i,n,c,h,p) for n in range(3,56,2) if n not in ranks[k] or k==1 and n==13)
if __name__=='__main__':
    if not __debug__:raise RuntimeError("enable assertions")
    print("PASS tube joins",event_glue())
    for k in range(3):
        print("PASS odd rank and multiplier checks, branch",k,"pieces",sum(rank_block(k,i) for i in range(pieces[k])),flush=True)
