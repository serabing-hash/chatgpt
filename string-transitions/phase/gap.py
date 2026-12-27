from verify import *
from math import factorial
L=a('.358');H=a('.973')
def test(j,i,end):
    # Taylor gap from X_i into plateau j. d=absolute displacement.
    direction=1 if i==j else -1
    delta=direction*(end-X[i])
    assert 0<delta<a('.122')
    A,B,dA,d2A,*_=coeff(X[i],j)
    assert dot(g,A).contains(0)
    first=2
    if i==3:
        assert dot(g,dA).contains(0)
        first=3
    N=33
    F=[A,dA,d2A]
    for n in range(3,N):
        F.append([-4*r[j]*T[k]*F[-2][k] for k in J])
    G=[-direction**n*dot(g,F[n-1])/factorial(n) for n in range(first,N)]
    bound=sum(abs(g[k])*(abs(F[N-1][k])+2*t[k]*r[j].sqrt()*abs(F[N-2][k])) for k in J)/factorial(N)
    G.append(a(0,bound))
    if j==0:G[1]-=75*(R**a('.446')-1)/3
    if j==4:G[1]-=45*(R-R**a('.686'))/3
    Ncell=2048
    phi=poly(G)
    mn=min(phi(delta*(a(k)+a('.5','.5'))/Ncell).lower() for k in range(Ncell))
    assert mn>0,(j,i,mn)
    print('Gap',j,i,mn.str(6))
def verify_gap():
    assert X[1]*w<a('.5198') and X[4]>a('.86458')
    assert a('.47258')+a('.392')*R**(-a('.3255')/2)+a('.14742')*R**(-a('.686')/2)<H
    test(0,1,L);test(4,4,H)
    for j in range(1,4):
        for i in [j,j+1]:test(j,i,(X[j]+X[j+1])/2)
if __name__=='__main__':verify_gap()
