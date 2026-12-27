"""Interval contact and rank tests for three candidate transition points.

Run using python-flint 0.9.0 with seeds.txt in the script's folder.
Each row is s[4], p[4], q[6], M, eta, D. The estimates are for all
solutions of the event equations within 1e-24 of that row in max norm.
Existence of those solutions is a separate check. Exact equations used:
the Dirichlet and mixed endpoints; equal contact values and zero first
derivatives at four sites; zero third-site curvature at the last event.
"""
from pathlib import Path
from itertools import combinations
from flint import arb as F, arb_mat, ctx

ctx.prec = 192
PI = F.pi()
HALF = PI / 2
RAD = F(0, "1e-24")
RANKS = [(5,7,9,11,23,25), (5,7,11,13,23,25), (5,7,11,13,23,25)]


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def shift(z, b):
    # J_b(z)-z is the principal atan because cos^2+b sin^2 > 0.
    s, c = z.sin_cos()
    den = c*c+b*s*s
    check(den > 0, "indeterminate angular shift")
    return (((b-1)*s*c)/den).atan()


def check_ranks(ranks, c, V, w, length, D):
    optical = [a*b for a, b in zip(w, length)]
    L = sum(optical)
    A = (1+D).log()/2
    delta = HALF-V*c*L
    # The defect from free travel is at most A/2. The selected roots
    # are the intended ones by the endpoint equations and angle indices.
    check(abs(c*L-PI)+A/2 < HALF, "ground-state index")
    for n in ranks:
        check(abs(n*delta)+A/2 < HALF, "mixed index")
    check(delta > 0 and 73*delta-A/2 > F("0.01"), "tail from 73")
    for n in range(3, 73, 2):
        if n in ranks:
            continue
        t = n*V*c
        theta = t*optical[0]
        for j in range(1, len(w)):
            theta += shift(theta, w[j]/w[j-1])+t*optical[j]
        check(n*HALF-theta > F("0.002"), f"rank {n} is unresolved")
    print("  Frequency indices verified. All other odd ranks have")
    print("  angular slack >0.002 through 71 and >0.01 from 73.")


def advance(state, t, w, l):
    # State uses displacement and physical derivative divided by t.
    u, d = state
    k, y = t*w, d/w
    b, a = (k*l).sin_cos()
    integral = (u*u+y*y)*l/2+(u*u-y*y)*a*b/(2*k)+u*y*b*b/k
    return (u*a+y*b, d*a-u*w*b), integral


def layer(states, ts, w, l):
    pairs = [advance(state, t, w, l) for state, t in zip(states, ts)]
    return [x[0] for x in pairs], [x[1] for x in pairs]


def jet(states, ts, rho, coeff):
    # W_x, W_xx, W_xxx in physical fixed-end coordinates x.
    f1 = 2*PI*dot(coeff, [u*u for u,d in states])
    f2 = 4*PI*dot(coeff, [u*d*t for (u,d),t in zip(states,ts)])
    f3 = 4*PI*dot(coeff, [(d*d-rho*u*u)*t*t
                          for (u,d),t in zip(states,ts)])
    return f1, f2, f3


def fourth_bound(states, ts, w, coeff):
    # d^2+w^2 u^2 is conserved within a layer, 2w|ud| <= d^2+w^2u^2.
    return 8*PI*sum(abs(f)*t**3*w*(d*d+w*w*u*u)
                    for (u,d),t,f in zip(states,ts,coeff))


def compare_layer(states, ts, w, coeff, length, offset, ix, flat):
    # ix=0..4 in order of increasing x. The flat site is x=1-s3,
    # which is boundary number 2 counting the fixed end as 0.
    B = fourth_bound(states, ts, w, coeff)
    stack = [(0, 0)]
    count = high = 0
    volume = 0
    while stack:
        depth, k = stack.pop()
        left = k == 0 and ix > 0
        right = k+1 == (1 << depth) and ix < 4
        radius = length / (1 << (depth+1))
        center = (2*k+1)*radius
        mid, integ = layer(states, ts, w, center)
        gap = offset+2*PI*dot(coeff, integ)
        g1,g2,g3 = jet(mid, ts, w*w, coeff)
        h = radius
        upper = (gap + abs(g1)*h + abs(g2)*h*h/2
                 + abs(g3)*h**3/6 + B*h**4/24)
        if not (left or right):
            good = upper < 0
        elif left and right:
            good = False
        elif flat and left and ix == 2:
            # W'' vanishes at left, W''' < 0 implies W'' < 0 inside.
            good = g3+B*h < 0
        elif flat and right and ix == 1:
            good = g3-B*h > 0
        else:
            # W'(site) = 0, strict concavity up to the endpoint.
            good = g2 + abs(g3)*h + B*h*h/2 < 0
        if good:
            high = max(high, depth)
            count += 1
            volume += 1 << (40-depth)
        else:
            check(depth < 40, f"unresolved gap {ix} at {depth}, {k}")
            stack.extend(((depth+1, 2*k), (depth+1, 2*k+1)))
    check(volume == 1 << 40, "coverage")
    return count, high


def check_dual(states, integrals, ts, rho, w, length, q, flat):
    norms = [dot(rho, r) for r in zip(*integrals)]
    check(all(x > 0 for x in norms), "norm")
    coeff = [v/n for v,n in zip([F(1)]+[-t for t in q], norms)]
    # Contact equality allows loss evaluation relative to each left
    # boundary. For the first layer subtract the first contact value.
    value = 2*PI*dot(coeff, integrals[0])
    counts = []
    for ix in range(5):
        off = -value if ix == 0 else F(0)
        counts.append(compare_layer(states[ix], ts, w[ix], coeff, length[ix],
                                    off, ix, flat))
    print("  Strict dual loss outside the four sites.")
    print("  Layer (terminal cells, maximum depth):", counts)
    # The 6 q columns in the conditions on W have full rank: four
    # point values for W', three interval integrals, and sum q=1.
    mat = [[F(1)]*6]
    for ix in (1,2,3,4):
        mat.append([u*u/n for (u,d),n in zip(states[ix][1:],norms[1:])])
    for ix in (1,2,3):
        mat.append([a/n for a,n in zip(integrals[ix][1:],norms[1:])])
    for row in combinations(range(8),6):
        det = arb_mat([mat[i] for i in row]).det()
        if abs(det) > F("1e-10"):
            print("  Unique dual candidate: rows",row,"|det| > 1e-10.")
            break
    else:
        raise ArithmeticError("dual uniqueness")
    for ix in (1,2,3,4):
        if flat and ix==2:
            continue
        check(jet(states[ix],ts,rho[ix],coeff)[1] < F("-0.06"),
              "second derivative")
    print("  W'' < -0.06 at every nonflat site.")
    if flat:
        a = -dot(coeff, [t*t*d*d for (u,d),t in zip(states[2],ts)])
        b = -dot(coeff, [t*t*u*u for (u,d),t in zip(states[2],ts)])
        bp = -2*dot(coeff, [t**3*u*d for (u,d),t in zip(states[2],ts)])
        arc = a/b
        check(b>86 and bp>142, "beta or beta prime")
        check(rho[2]<F("1.204") and F("1.214")<arc<F("1.216")
              and rho[1]>F("1.313"), "intermediate density")
        check(4*PI*(a-rho[2]*b) > 12 and 4*PI*(a-rho[1]*b) < -107,
              "one-sided cubic contacts")
        print("  Flat site: W''' in s >12 on left and <-107 on right.")
        print("  beta>86, beta'_x>142, rho_low<1.204,")
        print("  1.214<alpha/beta<1.216, rho_high>1.313.")


def run(row, z):
    print("Event",row+1)
    check(len(z)==17,"seed shape")
    s,p,q,M,e,D = z[:4],z[4:8],z[8:14],z[14],z[15],z[16]
    c = PI-D*e
    V = (D*M/(4*PI)).exp()/2
    ranks = RANKS[row]
    ts = [c]+[n*V*c for n in ranks]
    rho = [1+D*sum(p[:i]) for i in range(4,-1,-1)]
    w = [a.sqrt() for a in rho]
    ends = [F(0)]+[1-a for a in s[::-1]]+[F(1)]
    length = [b-a for a,b in zip(ends,ends[1:])]
    check(all(h>0 for h in length+p) and D>0 and c>0,"interior")
    zero = [2,3,None][row]
    check(all(t > F("0.003") for i,t in enumerate(q) if i!=zero),
          "positive dual multipliers")
    check_ranks(ranks,c,V,w,length,D)
    states,integrals = [[(F(0),F(1)) for _ in ts]],[]
    for wi,l in zip(w,length):
        a,b = layer(states[-1],ts,wi,l)
        states.append(a)
        integrals.append(b)
    check_dual(states,integrals,ts,rho,w,length,q,row==2)


if __name__ == "__main__":
    lines = Path(__file__).with_name("seeds.txt").read_text().splitlines()
    check(len(lines)==3,"seed count")
    for i,line in enumerate(lines):
        run(i,[F(v)+RAD for v in line.split()])
    print("PASS: contact and slack tests conditional on event equations.")
