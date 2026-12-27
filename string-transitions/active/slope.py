from endpoints import *
def check():
    Hmin=A(5);Hmax=A(-5)
    for j in range(3580,4396):
        p=(A(j)+A('.5 +/- .5'))/10000
        h=[(2*p).sin()+(2*n*V*p).sin()/(n*V) for n in J]
        corrected=[u+2*(A('.416')-p)*((2*p).cos()+(2*n*V*p).cos()) for u,n in zip(h,J)]
        Hmin=Hmin.min(low(corrected))
        Hmax=Hmax.max(-low([-a for a in h]))
    print('H',Hmin,Hmax)
    L=pi-d
    W=[(35800,101200,1205),(37780,47258,1720),(40280,43958,1535),(51980,86458,3125),
       (55330,72078,145),(72115,86358,335),(86580,101200,1150),(91880,97058,785)]
    def h0(x):
        return (L-x)*(2*x).cos()
    A_lo=L-2*T*sum(m*h0(A(a)/100000) for a,b,m in W)/10000
    A_hi=L-2*T*sum(m*h0(A(b)/100000) for a,b,m in W)/10000 + 2*T*T*(2*T).exp()*(L-A('.358'))
    print('integral E',A_lo,A_hi)
    R=(4*T).exp()
    lo=V*Hmin/(4*R*A_hi)
    hi=V*Hmax/(4*R*A_lo)
    print('slope',lo,hi)
    assert A('.0218')<lo and hi<A('.0274')
    print('slope PASS')
check()
