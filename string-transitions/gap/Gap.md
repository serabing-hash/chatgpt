# A strict gap to the limiting score near the third candidate event

## Result and hypotheses

For symmetric monotone strings, use the normalization and the finite-maximizer argument in ranks/Proof.md. Write $R=e^{4T}$ and
$$
T_- = 0.08961452,\qquad T_+ = 0.08961456,\qquad T_-\le T\le T_+ .
$$
Suppose a maximizer has $V(R)\ge v=0.51228065$. Then every maximizer satisfies
$$
d=\pi-cL> D=0.078315,\qquad f_\infty=\frac{\pi/2}{\pi-d}>0.51278287652 .
$$
The hypothesis on the lower bound is essential. Its truth at a specified contrast requires a feasible lower construction at that contrast or at a smaller one. This argument supplies no such construction. It applies to the third candidate event once its separately certified score and contrast are used. The score interval and this localization alone do not establish global optimality of that candidate.

Combine with the upper certificate $V(R)<u=0.512287$ for $T\le T_+$. For every odd full-string index $n\ge59$, the phase bound gives
$$
f_n\ge\frac{\pi/2-T/n}{\pi-d}>
\frac{\pi/2-T_+/59}{\pi-D}
=0.51228703807\ldots>u.
$$
Thus only the 28 odd full-string ranks from 3 to 57 can be active at a maximizing string. This is an assertion about the original infinite problem. It does not prove that dropping all later ranks before optimization preserves the set of maximizers.

## Cubic necessary test

Scale to $c=1$, so the optical length is $\pi-d$. Suppose toward a contradiction that $d\le D$. The limiting score gives $d\ge d_0=\pi-\pi/(2v)=0.07531184287618\ldots$. The structural theorem gives full contrast and forces all variation past the optical point $\pi/2$. By the transfer expansion in Section 10 of the main paper, the terminal complex coordinate has the form
$$
Z(t)=a_t Z_0+b_t\overline{Z_0},\quad
a_t=\int e^{it(\pi-x)}\,dP_e(x),\quad
b_t=\int e^{-it(\pi-x)}\,dP_o(x).
$$
Both measures are positive on $[d,\pi-d]$, with masses $\cosh T,\sinh T$. For step profiles the no-flip term contributes at least unit mass at $d$. This persists under the common weak limit for monotone profiles, since $P_e-\delta_d$ stays positive. Each elementary rotation and hyperbolic drop has real determinant one, so $|a_t|^2-|b_t|^2=1$ for real $t$, also in the weak limit. By uniqueness of Fourier transforms of finite measures,
$$
P_e*\widetilde P_e-P_o*\widetilde P_o=\delta_0.
$$
The tilde reflects a measure about zero. Autocorrelations are even and the phase prefactors disappear.

Set $S=\sinh T$, $C=\cosh T-1$, $U=P_e-\delta_d$, and take $X,Y,Z$ independent of law $P_o/S$. Test the identity against $h(d+|s|)$ to obtain
$$
2\int h\,dU=S^2\,\mathbb E h(d+|X-Y|)
-\iint h(d+|x-y|)\,dU(x)dU(y).
$$
Atoms and coincidences are included. For $n=5,7,11,13,23,25$ in this order define
$$
f(x)=(\sin x,(\sin(nv(x-d_0)))_n),\qquad
a(x)=(-\sin x,(\sin(nv(x-d_0)))_n).
$$
The first component of $\int a\,dP_e+\int f\,dP_o$ is zero by the DD equation, and the remaining components are nonnegative by the mixed inequalities with $T_++25v(T_+-d_0)<\pi$. Applying the identity to $a$ and using the mass $C$ of $U$ gives $\mathbb E B_d(Y,Z)\ge0$ componentwise, with
$$
 B_d(y,z)=a(d)+\tfrac S2(f(y)+f(z))
 +\tfrac{S^2}2 a(d+|y-z|)+\tfrac{C^2}2\mathbf 1.
$$
This uses the absolute entry bound $C^2/2$ for the omitted signed integral.

Set $l=0.07531$, $W=2.991$. The seven exact decimal rows $p_i$ of lambda59.txt give
$$
\lambda(x)=\sum_{i=0}^6 p_i\binom6i q^i(1-q)^{6-i},\qquad q=(x-l)/W.
$$
Its components are nonnegative on $[l,l+W]$, an interval containing $[d,\pi-d]$. Consequently
$$
 H_d(x,y,z)=\tfrac13\sum_{\mathrm{cyc}}\lambda(x)\cdot B_d(y,z)
 \quad\text{satisfies}\quad \mathbb E H_d(X,Y,Z)\ge0 .
$$
Independence of the multiplier draw from the other two is necessary here. The interval verifier proves $H_d<0$ throughout $d\in[l,D]$, $(x,y,z)\in[l,l+W]^3$ uniformly in the specified $T$ range, a contradiction.

## Verification of the continuum bound

Run `python verify_gap.py` and then `python consequences.py` in this directory using NumPy and python-flint without optimization flags. The LP that discovered the multiplier plays no part in certification.

1. Evaluate at $T_+$ with $S_+,C_+$ and write $S_-,C_-$ for the values at $T_-$. The absolute difference in $H_d$ due to varying $T$ is at most
$$
 \max_i\|p_i\|_1\big[(S_+-S_-)+(S_+^2-S_-^2)/2+(C_+^2-C_-^2)/2\big]
 <1.5\cdot10^{-7}.
$$
This follows termwise from the unit bounds on each sine and the convex hull property of Bernstein polynomials. The code adds the computed error once.

2. Let $m_j$ be the componentwise maximum absolute Bernstein control coefficient of the $j$th derivative of $\lambda$ for $j=0,1,2$. The derivative coefficients are successive forward differences with factors $6/W$ and $5/W$. Put $t=(1,(nv)_n)$ and $A=(D,(nv(D-d_0))_n)$. At $T_+$, a bound on the sum of separate absolute spatial Hessian entry suprema on any ordered chamber is
$$
 M_x=m_2\cdot(A+S_++S_+^2/2+C_+^2/2)
   +2(S_++S_+^2)m_1\cdot t+(S_++2S_+^2)m_0\cdot t^2.
$$
The three terms come from differentiating the multiplier twice, both factors once and the bracket twice. Products, powers and additions of scalars to vectors inside dot products are componentwise. A bound for the second derivative in $d$ is $M_d=m_0\cdot[(A+S_+^2/2)t^2]$.

3. Interpolate linearly between three equally spaced $d$ endpoints at cost at most $M_d((D-l)/2)^2/8$. For each endpoint, subdivide spatial cubes dyadically. At side $h$ the spatial error is at most $M_xh^2/8$. The proof uses ordered chambers because of the absolute values. Dyadic coordinate intervals on a cube are either equal or disjoint in their interiors. Clipping equal intervals to an ordering produces a simplex with its vertices at cube corners. Any point lies in the convex hull of corners in its own chamber. Apply Taylor's formula about that point with the resulting convex weights. First derivatives cancel. The weighted second moment for each coordinate deviation is at most $h^2/4$, and mixed moments of absolute deviations satisfy the same bound by Cauchy–Schwarz. Each Hessian bound is taken on the smooth formula on this chamber, including its one-sided boundary extension. Taking all eight corners as possible maxima is safe. Symmetry permits pruning cubes whose lower indices are out of order. This argument avoids interpolation across a nonsmooth diagonal.

4. The fixed point scale is $Q=5\cdot10^8$. Arb checks rounding error below two units per entry of each multiplier and each of the four bracket terms. The true bracket has absolute entries below $0.4$ and the rounded multiplier in original units is bounded by three. Thus the dot product error is below $7(3\cdot8+0.4\cdot2)/Q<175/Q$. The cyclic integer sum in absolute value is at most $3\cdot7\cdot3(0.25+0.1+0.1+0.01)Q^2<7.25\cdot10^{18}$, which fits signed 64-bit arithmetic. Hence the optional floor of $-8\cdot10^{18}$ on the exclusion threshold cannot exclude a cube that would otherwise require subdivision. The actual test compares the sum with the downward-rounded negative of $3Q^2$ times the total error allowance. Printed node values are diagnostics only. No floating-point diagnostic decides acceptance.
