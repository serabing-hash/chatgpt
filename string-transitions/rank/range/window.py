"""Exact finite-rank reduction for 0 < T <= .09.
Needs Python 3 and python-flint. No seed files, numerical optimizer,
external inputs or assumed benchmark scores. Run python window.py.
"""
from flint import arb,ctx
if not __debug__:
    raise RuntimeError('Enable assertions.')
ctx.prec = 128
pi=arb.pi()
a=pi/2
lam=arb(8399)/10000
Tmax=arb(9)/100
N=1251
W=arb(515)/1000

# Two four-jump families from the midpoint, in optical position.
# Coordinates y and the first three normalized logarithmic masses p are
# (constant + slope*T)/10^7. The fourth mass completes the unit sum.
families=[
 ([4289630,6788700,7620555,10243976,3289134,3270920,773612],
 [-959679,-4138880,-8844082,-3675441,-2215833,-11187924,11409410]),
 ([4113859,7343917,8345181,10082600,3632425,4439134,-30851],
 [1036867,-6167213,-9336835,-7028624,755169,-33056946,27509490])]

def odd_ratio(x,method):
    # tanh(x)/x and atan(x)/x, continued by one at zero.
    # Both functions are even and decrease in absolute argument.
    u=abs(x).upper()
    l=abs(x).lower()
    lo=method(u)/u if u>0 else arb(1)
    hi=method(l)/l if l>0 else arb(1)
    return lo.union(hi)

def witness(family,T):
    z0,z1=families[family]
    args=[(r+s*T)/10**7 for r,s in zip(z0,z1)]
    y=args[:4]
    p=args[4:]+[1-sum(args[4:])]
    if not (0<y[0]<y[1]<y[2]<y[3]<pi-T and all(w>0 for w in p)):
        return False
    v=a/(pi-lam*T)
    k=[m*odd_ratio(m*T,arb.tanh) for m in p]
    def shift(t,sign):
        d=arb(0)
        for x,w in zip(y,k):
            ss,cc=(2*(t*x+T*d)).sin_cos()
            r=sign*w*ss/(1-T*sign*w*cc)
            d+=r*odd_ratio(T*r,arb.atan)
        return d
    ground=shift(arb(1),1)
    # Higher odd ranks follow from |mixed phase shift| <= T.
    if not ground-lam > 1/(55*v):
        return False
    for n in range(3,55,2):
        t=n*v
        if not ground-lam > shift(t,-1)/t:
            return False
    return True

def cover(family,lo,hi,depth=0):
    assert depth<=20
    if witness(family,lo.union(hi)):
        return (1,depth)
    mid=(lo+hi)/2
    n1,d1=cover(family,lo,mid,depth+1)
    n2,d2=cover(family,mid,hi,depth+1)
    return n1+n2,max(d1,d2)

# gamma_n for n=5,7,...,29, scaled by 10^8. Interpolate between
# T=.059 and T=.0896, and keep constant on the two exterior intervals.
A=[13085598,20237021,359837,11867232,0,5289190,815660,1638006,894657,267956,467548,0,109280]
B=[11969422,20376905,0,11939725,904,5278947,958394,1609876,1032311,256899,545187,0,133944]
# T scaled by 10^4, endpoint upper bounds M+ and M- scaled by 10^5.
knots=[(0,83370,19217),(150,83146,18062),(300,82922,16911),
       (450,82697,15763),(590,82486,14694),(700,82661,13713),
       (800,82820,12824),(850,82899,12381),(896,82971,11973),
       (900,82991,11943)]

def endpoint(t,mp,mm):
    T=arb(t)/10000
    v=a/(pi-lam*T)
    r=arb(max(0,min(306,t-590)))/306
    g={5+2*j:((1-r)*u+r*w)/10**8 for j,(u,w) in enumerate(zip(A,B))}
    assert all(0<=w for w in g.values()) and sum(n*w for n,w in g.items())<arb('5.051')
    M=2048
    h=a/(2*M)
    B2=sum(n*n*w for n,w in g.items())+1/(v*v)
    for j in range(M):
        x=(2*j+1)*h
        s,c=((a-x)/v).sin_cos()
        q=l=arb(0)
        for n,w in g.items():
            y,z=(n*x).sin_cos()
            q+=w*y
            l+=n*w*z
            if n==5: s5,c5=y,z
        assert q+s+h*abs(l-c/v)+B2*h*h/2 < arb(mp)/10**5
        assert q-s+h*abs(l+c/v)+B2*h*h/2 < arb(mm)/10**5
        s3,c3=(3*x).sin_cos()
        q,l=(s5-s3)/4,(5*c5-3*c3)/4
        B3=arb(34)/4+1/(v*v)
        assert q+s+h*abs(l-c/v)+B3*h*h/2 < arb('.7695')
        assert q-s+h*abs(l+c/v)+B3*h*h/2 < arb('.5005')

def separator():
    for knot in knots:
        endpoint(*knot)
    for (l,p1,q1),(r,p2,q2) in zip(knots,knots[1:]):
        T=arb(r)/10000
        h=arb(r-l)/10000
        err=(lam*h)**2/8
        mp=arb(max(p1,p2))/10**5+err
        mm=arb(max(q1,q2))/10**5+err
        S=T.sinh()/T
        C=(T.cosh()-1)/T
        base=lam*(1-(lam*T)**2/6)
        m=base-S*mp-C*mm
        print('T x 10000 in [%d,%d], margin/T >'%(l,r),m)
        assert base > 0 and m>arb('.00260')
        assert lam*T<mp and mm>0
        assert arb('.7695')+err<arb('.770') and arb('.5005')+err<arb('.501')
        h3=base-S*arb('.770')-C*arb('.501')
        assert 4*h3/(3*pi*T.exp())>arb('.016')
    T=Tmax
    b=arb('5.051')*W-T.cos()
    assert 0<b<arb('1.606')
    assert (a+T/N)/(pi-T)<W and T+29*W*T<pi and T.cos()>T.exp()-1
    assert 29*T/N<pi and lam>arb(2)/N
    assert arb('.00260')/b > arb('.00161') and N*arb('.00161')/2>1
    assert 5*W/4 < T.cos()
    H=lam/2-(2*T).exp()*T/(2*arb(2).sqrt())*arb('1.4')
    edge=(2*H/arb('1.4')).asin()/2
    assert H>0 and edge > arb('.275')
    print('Endpoint buffer >=',edge)

if __name__=='__main__':
    print('R upper endpoint', (4*Tmax).exp())
    cut=arb(47)/1000
    print('Family 1 leaf count, max depth',cover(0,arb(0),cut),flush=True)
    print('Family 2 leaf count, max depth',cover(1,cut,Tmax),flush=True)
    separator()
    print('All inequalities verified.')
