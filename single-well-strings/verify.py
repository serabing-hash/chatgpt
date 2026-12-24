"""Exact checks for Sharp frequency ratios for single-well strings.
Uses only the Python standard library. No finite test certifies an infinite theorem.
"""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

def require(ok, *detail):
    if not ok:
        raise ArithmeticError(detail)

def envelope(kind, m, j):
    p = m + (m % 2 if kind == "C" else 0)
    return 2*((j+p-1)//p)-1 + int(p>m and j%p==0)

def count(kind, m, a):
    k = (a+1)//2
    return (m-1)*k+a if kind=="C" and m%2 else m*k

def merge(kind,m,N):
    # Only the nonzero reference blocks of Section 5 are used here.
    odd=list(range(1,2*N,2))
    even=list(range(2,2*N+1,2))
    half = kind=="C"
    reg = (m+1)//2 if half else m
    short = kind=="B" or (half and m%2==0)
    mixed = odd*reg
    fixed = odd*reg if short else odd*(reg-1)+even
    terms = mixed+fixed if half else (mixed if kind=="A" else fixed)
    return sorted(terms)[:N],reg+int(short)

def rational():
    errors={}
    e=F(1,1000)
    diag={}
    for j in (3,5):
        # 2 cos(k pi x) sin(j pi x) = sin((j+k) pi x)+sin((j-k) pi x).
        coeff={}
        for k,c in ((2,10),(6,-1)):
            for r in (j+k,j-k):
                if r:
                    coeff[abs(r)]=coeff.get(abs(r),F(0))+F(c if r>0 else -c,2)
        diag[j]=coeff.pop(j,F(0))
        norm2=sum(x*x for x in coeff.values())
        require((diag[j],norm2)=={3:(F(1,2),F(201,4)),5:(0,F(101,2))}[j],j)
        L=j*j/(1-11*e)
        gap=2*j-1-22*e*L
        require(gap>0 and norm2<=51,j)
        errors[j]=51*e*e*L/gap
        print("mode",j,"diagonal",diag[j],"off_norm_squared",norm2,
              "gap",gap,"error",errors[j])
    bound=F(25,9)*(1+e*diag[3]-errors[3])/(1+e*diag[5]+errors[5])
    require(bound==F(26438789993,9515579862) and bound>F(25,9),bound)
    print("lambda_5/lambda_3 lower bound",bound,"excess",bound-F(25,9))

def uniform(kind,m,ell):
    # Use a rational upper bound on K and test the two worst endpoints.
    K=2*ell+isqrt(ell-1)+1+2
    p=m+(m%2 if kind=="C" else 0)
    P=2*ell
    for divisor in (5,11,100):
        s=F(1,divisor*K)
        delta=K*s*s
        low=(1-delta)/(1+3*delta/s)
        high=(1-delta)*(1-P*s)/((1+3*s*s/p)*(1+p*s/2))
        require(P*s<1 and 1-min(low,high)<=4*K*s,kind,m,s)

def indices(kind,N=100):
    for m in range(1,N+1):
        entries,ell=merge(kind,m,N)
        require(len(entries)==N and entries[m-1]==1,kind,m)
        uniform(kind,m,ell)
        for j,a in enumerate(entries,1):
            require(a==envelope(kind,m,j),kind,m,j)
            require(count(kind,m,a-1)<j<=count(kind,m,a),kind,m,j)
    triples=0
    best=F(0)
    for m,h,n in combinations(range(1,N+1),3):
        a,b,c=(envelope(kind,x,y) for x,y in ((m,h),(h,n),(m,n)))
        require(9*c<=7*a*b,kind,m,h,n)
        if c*best.denominator>best.numerator*a*b:
            best=F(c,a*b)
        triples+=1
    require(best==F(7,9) and [envelope(kind,x,y) for x,y in
            ((2,4),(4,8),(2,8))]==[3,3,7],kind)
    print(kind,"rank checks",N*N,"triples",triples,"best product",best,
          "uniform bound tests",3*N)

if __name__=="__main__":
    rational()
    for family in "ABC":
        indices(family)
    print("PASS: exact arithmetic and specified finite checks.")
