from flint import arb as A, ctx
ctx.prec=100
if not __debug__:raise ArithmeticError('enable assertions')
T=A('0.089614555 +/- 0.000000005')
V=A('0.51228078 +/- 0.00000013')
d=A('0.07962 +/- 0.00078')
pi=A.pi()
dv=pi-pi/(2*V)
J=[5,7,11,13,23,25]
def low(values):
    # Fill residual weights by nondecreasing cost with nested caps.
    v=[a.lower() for a in values]
    p=[161,469,26,0,0,0]
    for i in sorted(range(6),key=v.__getitem__):
        c=([305,633,234,203,147,147][i]-p[i])
        if i>=3:c=min(c,203-sum(p[3:]))
        if i>=4:c=min(c,147-sum(p[4:]))
        p[i]+=min(1000-sum(p),c)
    assert sum(p)==1000
    return sum(k*a for k,a in zip(p,v))/1000
for l,h,side in [(1910,3580,0),(10120,12790,1)]:
    worst=A(5)
    for j in range(l,h):
        x=(A(j)+A('.5 +/- .5'))/10000
        if side==0:
            v=[(2*x).cos()+(2*n*V*x).cos() for n in J]
        else:
            v=[-(2*(x+d)).cos()-(2*n*V*(x+d-dv)).cos() for n in J]
            v=[a*(-2*T).exp() if a>0 else a*(2*T).exp() for a in v]
        worst=worst.min(low(v))
    print(side,worst)
    assert worst>0
ell=A('.250')
D=A('1.432')
assert A('.654')*D.sqrt()/pi<ell
A0=8*D*D.sqrt()*pi**3*(1+A('12.5')**3)/1536
B=4*pi**2*A('.432')/48
C=A('.216')*ell**3*(A0*ell+B)
assert C<A(".458") and C*V<A(".235") and A(".235")/77**4 < A("6.75e-9")
print('log coefficient',C,'score coefficient',C*V)
print('PASS')
