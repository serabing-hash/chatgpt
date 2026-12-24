"""Independent floating-point phase diagnostics. No third-party packages."""
from math import atan, atan2, cos, floor, pi, sin, sqrt

def angle(t,lengths,q):
    x=0.0
    for i,a in enumerate(lengths):
        if i:
            # Lift the phase across the interface, retaining the half-turn index.
            turns=floor(x/pi)
            r=x-turns*pi
            x=turns*pi+atan2(q*sin(r),cos(r))
        x+=a*t
    return x

def root(j,mixed,lengths,q):
    target=(j-0.5 if mixed else j)*pi
    lo,hi=0.0,1.0
    while angle(hi,lengths,q)<target:
        hi*=2
    for _ in range(90):
        mid=(lo+hi)/2
        if angle(mid,lengths,q)<target:
            lo=mid
        else:
            hi=mid
    return (lo+hi)/2

def frequencies(kind,m,N,s):
    r=(m+1)//2 if kind=="C" else m
    lengths=[pi/2]*r
    if kind=="B" or (kind=="C" and m%2==0):
        lengths.append(pi*s*s/2)
    q=s**6
    bc={"A":[True],"B":[False],"C":[True,False]}[kind]
    return sorted(root(j,mixed,lengths,q) for mixed in bc
                  for j in range(1,N+1))[:N]

def display(kind,m,N,s):
    values=frequencies(kind,m,N,s)
    if kind=="C" and m==3:
        beta=atan(1/sqrt(s**6))
        exact=(pi+beta)/(pi-beta)
        if abs(values[4]/values[2]-exact)>1e-9:
            raise ArithmeticError("two-layer comparison")
    print(kind,m,f"{s:.3f}"," ".join(f"{x/values[m-1]:.6f}" for x in values))

if __name__=="__main__":
    print("class m s and t_j/t_m for ranks 1 through 9")
    for kind,m in (("A",2),("B",2),("C",3),("C",4)):
        for s in (0.5,0.25,0.125):
            display(kind,m,9,s)
