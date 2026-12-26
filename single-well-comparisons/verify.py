"""Exact rational checks of the finite transition in Section 5.4.
Only Python 3.9+ standard library is needed. Run without -O.
"""
from fractions import Fraction as F
from itertools import combinations
from math import atan, tan, pi, sqrt

if not __debug__:
    raise SystemExit("Assertions disabled. Rerun without -O.")


def coefficients(D, M, delta):
    a = {1: F(-1)}
    for l in range(2, M+1):
        a[l] = (1 if l in D else -1) * delta * l**2 * (M+1-l)
    return a


def b(j, a):
    """pi^2 b_j, assembled using the sine product identity."""
    h = {2*l: v for l, v in a.items()}
    return sum((h.get(abs(j-k), F())-h.get(j+k, F()))**2 / (4*(j*j-k*k))
               for k in range(1, j+2*max(a)+1) if k != j)


def shifts(j, a):
    """Independent expansion of sin(jx) cos(2lx), retaining signed indices."""
    z = {}
    for l, v in a.items():
        for k in (j-2*l, j+2*l):
            if k and abs(k) != j:
                z[abs(k)] = z.get(abs(k), F()) + (v/2 if k > 0 else -v/2)
    return sum(v*v / (j*j-k*k) for k, v in z.items())


def check(D, M, delta, eps):
    a = coefficients(D, M, delta)
    assert sum(abs(a[l]) for l in a if l > 1) < F(1, 2)
    assert M*delta < 1 and 18*eps < delta/2
    # Use 3 < pi < 4 and pi^2 < 10. Quantities below are rational.
    assert 4*eps < F(9,2) and 24*eps < F(1,4)
    assert F(32,81) < 1 and eps < F(1,160) and 2*eps < F(1,320)
    linear = {j: -v/(2*j*j) for j, v in a.items()}
    linear[M+1] = F()
    for m, n in combinations(range(1,M+2),2):
        assert (linear[n]-linear[m])*(1 if m in D else -1) >= delta/2
    for j in range(1, 2*M+5):
        assert b(j, a) == shifts(j, a)
        if j>2*M:
            assert b(j,a) == sum(v*v/(8*(j*j-l*l)) for l,v in a.items())
    diffs = [b(j,a)-b(j+1,a) for j in range(M+1,2*M+1)]
    assert min(diffs)>0 and b(2*M+1,a)>0
    return [(10**6*x).__floor__() for x in diffs]


def corner(a, N=80):
    """Floating point cross-check of the Robin branch, not a certificate."""
    A = atan(sqrt(a)/2)/sqrt(a)
    beta = a*A/2
    values = []
    for j in range(1,N+1):
        v = (j-.5)*pi
        lo,hi = v,j*pi
        for _ in range(65):
            z = (lo+hi)/2
            if z-atan(beta/z) < v:
                lo = z
            else:
                hi = z
        z = (lo+hi)/2
        assert abs(z/tan(z)+beta)<1e-8
        values += [((z/A)**2-a)/(2*j-1)**2, ((j*pi/A)**2-a)/(2*j)**2]
    for i,j in combinations(range(2*N),2):
        assert (values[j]-values[i]) * (1 if (i+1)%2==0 else -1)>0
    return N*(2*N-1)


if __name__ == "__main__":
    d,e = F(1,10**6),F(1,10**9)
    cert = check({2,5},5,d,e)
    print("D={2,5} transition floors", *cert)
    for mask in range(16):
        D = {j for j in range(2,6) if mask & (1 << (j-2))}
        check(D,5,d,e)
    print("Exact sign tests for all 16 subsets of {2,3,4,5} passed.")
    print("Floating point pairs with the predicted parity:",sum(corner(a) for a in (.01,1,4,100)))
    print("Infinite-index conclusions rely on the proof, not the numerical tests.")
