# A finite witness at any prescribed positive resolution


Set $R=R_3$. Use $M,F,V$ of Pointwise.md. Let $V_k^{(6)}$ and $V_k^{(\infty)}$ be the maxima of $M$ and $F$ on step profiles with at most $k$ interior jumps on the half. These maxima exist by compactness of the finite parametrization and upper semicontinuity. For $k\ge4$ the candidate is feasible, and Theorem 1 of Pointwise.md applies to every six-test maximizer in this smaller class because its score is at least $v_*$. Hence the two values agree for every $k\ge4$.

**Theorem.** For every integer $N\ge1$ and either choice of objective,
$$
 0\le\log V-\log V_{2N}^{(j)}\le\frac{3.51}{N^4},\qquad
 0\le V-V_{2N}^{(j)}<\frac{1.81}{N^4},\qquad j=6,\infty .
$$
For example, a strict gain greater than $6.75\cdot10^{-9}$ would imply a strictly improving profile with at most 256 jumps on the half-string. No exhaustive search at that size is claimed.

### Proof

Take a six-test maximizer over the full class. Its contrast is full and by certificate/Relocation.md its optical support of variation lies within $[.191,1.279]$. We now work in physical position $x$ from the fixed end, with the ordinary drop probability $m=-d\rho/(R-1)$. This is a different measure from the one used in the optical comparison. From $c\ge\pi/\sqrt R$ by the half-Dirichlet variational principle, the physical diameter of the support is below $1.09\sqrt{1.432}/\pi<.416$. Enclose it in an interval of length $\ell=.416$ inside $[0,1]$. Set $D=R-1$ and
$$
 A=\frac{8(1.432)^{3/2}\pi^3(1+12.5^3)}{1536},\qquad
 B=\frac{4\pi^2\cdot.432}{48}.
$$

**Choice of cells.** Cut the interval into $N$ equal quantiles of the probability
$$
 \frac{3\,dx}{4\ell}+\frac{A\,dx+B\,dm}{4(A\ell+B)}.
$$
Split atoms among adjacent cells at a cut as necessary, allowing repeated cuts. For cell width $h_i$ and its share $m_i$ of $m$, the arithmetic-geometric mean inequality applied to three copies of $h_i/\ell$ and one copy of $(Ah_i+Bm_i)/(A\ell+B)$ gives
$$
 h_i^3(Ah_i+Bm_i)\le\ell^3(A\ell+B)/N^4. \tag{1}
$$

**Moment matching.** If the cell measure is supported at at most two points, keep it. This also handles empty and zero-width cells. Otherwise take its monic quadratic orthogonal to 1 and $x$. It has two simple roots strictly inside the convex hull of the support. Indeed if it had fewer than two interior sign changes, multiplying by the polynomial of those sign changes of degree at most one would give a fixed sign and a nonzero integral, a contradiction. Use those roots as nodes, with weights integrating affine functions exactly. Division by the quadratic gives exactness through degree three. Applying exactness to squares of the two affine interpolation functions proves positivity. Combine the rules into a new probability $m'$ on at most $2N$ sites.

Let $L_i$ denote integration over a cell against the original share minus the rule. Put
$$
 K_i(z)=L_i((x-z)_+^3/6).
$$
Then $K_i\ge0$. For a smooth function with nonnegative fourth derivative, its cubic Hermite interpolant matching values and slopes at both nodes is a lower bound. The interpolation remainder is a nonnegative derivative value divided by 24 times the square of the monic node polynomial, by repeated Rolle. Integrate this inequality using exactness and pass to the truncated cubic by smoothing with a positive mollifier. Its fourth derivative is a positive point mass before smoothing. The kernel vanishes at both endpoints. Moreover
$$
 \int K_i(z)\,dz\le m_i h_i^4/1536,\qquad
 \|K_i\|_\infty\le m_i h_i^3/48 . \tag{2}
$$
The integral equals $L_i(x^4/24)$ by cubic cancellation. Subtracting the square of the orthogonal polynomial from $x^4$ leaves degree at most three, and the rule vanishes on this square. Its integral is minimal among squared monic quadratics by orthogonality. Compare with the square of $(x-\mathrm{midpoint})^2-h_i^2/8$, bounded by $h_i^4/64$. For the other bound, cubic cancellation gives the same kernel using $(z-x)_+^3/6$. On the shorter side, keep the positive original integral only and use length at most $h_i/2$.

**One-sided spectral comparison.** Move along the chord $m_\tau=(1-\tau)m+\tau m'$ and $\rho_\tau=1+D m_\tau([x,1])$. Write $u_j$ for each instantaneous mode on the half normalized by $\int\rho_\tau u_j^2=1$. Use subscript 0 for the ground frequency $c$ and $n$ for the chosen mixed frequency $t_n$. Define $G_j(x)=\int_0^x u_j^2$. Differentiation of the simple eigenvalue along the bounded density chord gives
$$
 \frac{d}{d\tau}\log f_n
 =\frac D2\sum_i L_i(G_n-G_0).
$$
Indeed testing the differentiated equation against the mode cancels its derivative by integration by parts, giving $d\log t_j=-\int u_j^2\,d_\tau\rho_\tau/2$. Interchanging the two integrals gives the stated sign.

For each mode at frequency $t_j$,
$$
 dG_j'''=-8t_j^2\rho_\tau u_j u_j'\,dx-2t_j^2u_j^2\,d\rho_\tau.
$$
This follows by differentiating $G_j'''=2(u_j')^2-2t_j^2\rho_\tau u_j^2$ as a function of bounded variation. Taylor's integral formula with its third derivative measure gives $L_i(G_j)=\int K_i\,dG_j'''$. In detail, integrate the measure three additional times after recovering $G_j'''$ to obtain a cubic plus the translated truncated cubics defining $K_i$. Endpoint contributions vanish. Only the **open** cell matters, so $|d\rho_\tau|$ there has mass at most $D m_i$ even at a split atom.

For a mode $u$ of frequency $t$, the energy $E=(u'/t)^2+\rho_\tau u^2$ is nonincreasing since $dE=u^2d\rho_\tau$. Its integral is two. The quotient $E/\rho_\tau$ is nondecreasing since its differential is $(u'/t)^2d(1/\rho_\tau)$. Its right-hand limiting value is at most two, so $u^2\le2$ and $|uu'|\le t\sqrt{\rho_\tau}$. By comparison with density one, $c\le\pi$ and $t_n\le12.5\pi$ for the six ranks.

The measure $-2t_n^2u_n^2d\rho_\tau$ contributes nonnegatively to the lower estimate, by $K_i\ge0$. Only the subtracted ground measure can cost up to $4\pi^2D m_i\|K_i\|_\infty$. The two ordinary integral terms together cost at most $8(1.432)^{3/2}\pi^3(1+12.5^3)\int K_i$. Using (2) and (1),
$$
 \frac{d}{d\tau}\log f_n
 \ge-\frac D2\sum_i m_i h_i^3(Ah_i+B m_i)
 \ge-\frac{.432}{2}\ell^3(A\ell+B)N^{-4}>-3.51 N^{-4}.
$$
All six scores started at least at $V$. Integrate and take the minimum. This proves the log bound for six ranks. The matching optimal values give it for the full objective when $N\ge2$. At $N=1$ the constant density has $F=1/2$ and $V<.51228091$, which suffices directly. Use $1-e^{-x}\le x$ and $.51228091\cdot3.51<1.81$ for the second bound.

**Consequence for the existence question.** A strict improvement exists if and only if a finite step witness exists. In fact, if $V-v_*>\delta>0$, any $N$ with $1.81/N^4<\delta$ suffices. Strict inequalities allow rational approximation of the physical positions and heights within the constraints, since the six fixed eigenfrequencies vary continuously in $L^1$ and Theorem 1 applies above $v_*$. This gives a search for a positive witness with no a priori lower bound on its gain. Failure at any prescribed finite size alone cannot prove the exact equality $V=v_*$.
