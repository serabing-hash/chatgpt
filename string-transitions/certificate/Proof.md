# A global mass-redistribution obstruction at the third event


**Statement.** Take the event $R=R_3$ of the main paper, the third row of seeds.txt verified by events.py. Put $T=\log(R)/4$ and $v=C(R)$, the candidate value. On the half-string, start at the symmetry midpoint and measure optical distance $y=c\int\sqrt\rho$ toward the fixed end in each profile's own units $c=t_2$. Consider every competitor whose increases of log impedance are supported on the four **optical** sites $Y_i$ of the reference. The physical positions may vary. Write $p_i$ for the increase of $\log\sqrt\rho$ at $Y_i$ divided by $2T$. Thus $p_i\ge0$ and $\sum p_i\le1$. Let $P_i$ denote the candidate vector. Define
$$
H=\sum_{i=1}^4(P_i-p_i)_+,\qquad s=1-\sum_i p_i,\qquad
J=\{5,7,11,13,23,25\}.
$$
Then
$$
v-\min_{n\in J}f_n\ \ge\ 0.000117 H+0.00470s,
$$
strictly if $p\ne P$. In particular every distinct profile in this class loses. For example, transporting 1 percent of the total log-impedance budget to another of the four sites loses more than $1.17\cdot10^{-6}$ in score. The four-site assumption concerns reverse optical coordinates. It does not follow from a five-layer assumption alone.

The candidate coordinates are $Y=(0.4206777671,0.6791244820,0.7508464620,0.9452732850)$ and $P=(0.3700099049,0.1476750433,0.2434400100,0.2388750419)$, rounded here only. In the notation $s_i,p_i^{\rm phys},D,\eta,M$ of the third event data, use $s_0=0$, $w_j=\sqrt{1+D\sum_{i=1}^j p_i^{\rm phys}}$, $c=\pi-D\eta$, $v=\exp(DM/(4\pi))/2$, $Y_j=c\sum_{i=1}^j(s_i-s_{i-1})w_{i-1}$ and $P_i=\log(w_i/w_{i-1})/(2T)$. The invertible event equations with positive masses in events.py and the phase labels identify these frequencies. One may also check the labels directly, since the correction magnitude is at most $T$ and the reference optical length is $L=\pi-d_D$, giving $|nvL-n\pi/2|+T<\pi$ for all six tests. The terminal boundary equations and this inequality force the correct integer labels. Agreement in $P$ and $Y$ fixes all optical segment lengths and impedances up to a common factor. Full contrast fixes that factor, and normalizing physical half length fixes the resulting profile.

## Signed gradients

As in the three-drop certificate, each test uses a phase correction $d$ starting at zero. At a site with weight $p_i$ and optical position $Y_i$, put $b=\exp(2\sigma Tp_i)$ and $\theta=tY_i+d$ and update
$$
d\longleftarrow d+\arctan\frac{(b-1)\sin\theta\cos\theta}{\cos^2\theta+b\sin^2\theta}.
$$
Take $t=1,\sigma=1$ for $d_D$ and $t=nv,\sigma=-1$ for $d_n$. The latter subtracts the mixed initial antinode phase. Define
$$
F_n(p)=\frac1T\left(d_D-\pi+\frac{\pi}{2v}-\frac{d_n}{nv}\right).
$$
We have $F_n(P)=0$. The final mixed phase minus its target at $t=nv$ equals $-nvTF_n$. To compute a gradient, the phase derivative in the input angle is $B=b/(\cos^2\theta+b^2\sin^2\theta)$. Consequently $\partial_{p_i}(d/T)=2\sigma\sin\theta_i\cos\theta_i\prod_{k\ge i}B_k$.

For every nonempty set $S\subset\{1,2,3,4\}$ there is a convex combination $Q_S$ of the six $F_n$ such that on the **entire** closed mass simplex
$$
\partial_i Q_S>0.41\quad(1\le i\le4),\qquad
\partial_i Q_S-\partial_j Q_S>0.01\quad(i\in S,\ j\notin S). \tag{1}
$$
We prove (1) below. Given $p\ne P$, take $S=\{i:p_i<P_i\}$, which is nonempty. At any point of the chord from $P$ to $p$, let $b_0$ be the least derivative on $S$. Then
$$
\nabla Q_S\cdot(p-P)\le -b_0 H+(b_0-.01)(H-s)\le-.01H-.40s.
$$
Here $H-s$ is the sum of all gains. Integrating shows that some $F_n(p)\le-.01H-.40s$. The final mixed phase increases with relative frequency $t$ and has slope at most $(\pi+T)\exp(2T)$, since propagation adds optical lengths and subsequent jump slopes are at most $\exp(2Tp_i)$. Comparing its value at $nv$ and at the true frequency $nf_n$ gives
$$
v-f_n\ge\frac{vT}{(\pi+T)\exp(2T)}(.01H+.40s).
$$
The coefficient exceeds $.01187$. This proves the stated loss.

## Continuum certificate for (1)

Use the real plane to represent complex numbers, remove free rotations, and take initial vector $1$. The complex terminal vector $Z$ is a product of four real-linear maps acting on $1$. At a jump the rotated map is $\exp(Tp_i A_i)$, where $A_i$ is an orthogonal conjugate of $\operatorname{diag}(-\sigma,\sigma)$ by the fixed rotation through $tY_i$. Before removing rotation this multiplies the tangent by $b$ and preserves the direction convention above. The phase $d$ is the lifted argument of $Z$. Each $A_i$ has norm 1. Thus $|Z|\ge e^{-T}$ and every order-$k$ partial derivative, including repeats, has modulus at most $T^k e^T$. Differentiating $\operatorname{Im}\log Z/T$ three times gives the entrywise bound
$$
M=T^2(e^{2T}+3e^{4T}+2e^{6T})
$$
for third partials of $d/T$. Each component of $\nabla F_n$ therefore has Hessian entries bounded by $M(1+1/(5v))$.

Set $N=18$. Round cumulative masses $z_i=\sum_{k\le i}p_k$ to $\lfloor Nz_i+U\rfloor/N$ with the **same** uniform $U\in[0,1)$ throughout, then difference the rounded cumulative masses to obtain $\hat p$. This lies on the simplex lattice, has expectation $p$, and each coordinate is rounded to its two neighboring lattice values, giving variance at most $1/(4N^2)$. Thus $\mathbb E\|\hat p-p\|_1^2\le4/N^2$. The Taylor first-order terms average to zero. The error between a gradient component at $p$ and its expected lattice value is at most $E=2M(1+1/(5v))/N^2$, below $0.000615$. Passing to a difference of two components costs at most $2E$.

For mask $k=\sum_{i\in S}2^{i-1}$, line $k$ in dual.txt gives six nonnegative integer coefficients in ascending order of $J$. Divide by the row sum. At each of the 7,315 lattice points, fixed.py uses outward real balls to check every component against $0.41+E$ and every indicated difference against $0.01+2E$. This proves (1) throughout the closed simplex. The rows were selected numerically, but the solver has no role in the proof.

## A necessary condition for arbitrary competitors

Let $\nu$ be the normalized log-impedance increase measure in the same optical units for any competitor. Its mass is $1-s$. Transport to the four reference sites by any coupling with masses $p_i$, at mean absolute movement $D_1$ (the unnormalized integral). For finite jumps, moving a site of mass $h$ differentiates $d$ at that coordinate by $t(B-1)\prod B_{\rm later}$. Since $|B-1|\le e^{2Th}-1\le 2Th e^{2Th}$, the resulting change in any $F_n$ is at most $4e^{2T}D_1$. This also holds across crossings by continuity, merging split masses at coincident sites. The same bound extends to finite positive measures by approximation. For example, rounding every site into an optical mesh yields Cauchy phase corrections by this estimate, and their limits agree with the phases of the profile by convergence of cumulative impedances at continuity points and the integral equation in the optical coordinate. Specifically, in reverse physical coordinate $x$, writing $w=\sqrt{\rho}$ in optical units, the pair $(u,u_x/c)$ evolves with coefficient matrix $\bigl(\begin{smallmatrix}0&1/w\\-t^2w&0\end{smallmatrix}\bigr)$ in $y$. The bounded coefficients converge in $L^1$ and endpoint traces may be kept fixed. This also handles a jump rounded to the endpoint by extending the definition of the test corrections to closed position intervals.

Consequently a competitor satisfying all six tests $f_n\ge v$ must obey, for every such transport,
$$
.01 H+.40s\le4e^{2T}D_1.
$$
If all six tests are strict the inequality must be strict as well. This inequality alone does not exclude all moving-site or continuous competitors.

## Replay

Use Python 3 and python-flint 0.9.0 with assertions enabled. Run `python -B events.py` and `python -B fixed.py` in this directory. The event script and seeds are unmodified inputs from the local event calculation. The fixed-site argument uses only the third event enclosure and the six equalities, not global optimality. No claim of external verification or priority is made.
