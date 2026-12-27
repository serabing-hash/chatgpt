# A simultaneous improvement of six phase tests by moving outer mass


The redistribution estimates (1), (2) and the support assertion below also hold for every $1.431121215\le R\le\exp(4\cdot.08961456)$, taking $T=\log(R)/4$, $V(R)$ in (2), and keeping the four target positions at their fixed third-event values. The verifier uses the enclosing interval $[.08961455,.08961456]$ throughout. The comparisons to the reference value or its masses use $R=R_3$ only.

## Setting and result

Keep the conventions of Proof.md, in particular the four reference **optical** positions $Y_1,\ldots,Y_4$, $R=R_3$, $T=\log(R)/4$, $v=C(R)$ and $J=\{5,7,11,13,23,25\}$. The result concerns arbitrary symmetric densities nonincreasing on the left half, including densities with continuous or singular variation. In reverse optical distance, let $\mu$ be their log-impedance increase measure divided by $2T$, with total mass at most one. Write $s=1-\mu([0,3.24])$ for the unused budget. The optical length $L=\pi-d_D$ lies between $\pi-T$ and $\pi+T<3.24$. As usual ignore changes of a representative on a null set and use one-sided traces at endpoints.

For a threshold $0.51228065\le w\le0.512283$, set
$$
F_n(\mu;w)=\frac1T\left(d_D-\pi+\frac{\pi}{2w}-\frac{d_n}{nw}\right), \qquad n\in J,
$$
where the mixed correction $d_n$ is at relative frequency $nw$. The phase is lifted from the midpoint, so $F_n\ge0$ is equivalent to $f_n\ge w$.

**Relocation theorem.** Remove the mass from $[0,.19]$ and $[1.28,3.24]$ and redistribute it among the four reference sites, using respectively $(572,167,0,261)/1000$ and $(344,494,0,162)/1000$. Add the unused budget in proportions $(382,146,243,229)/1000$. Call the resulting measure $\mu'$. Then for each of the six ranks,
$$
F_n(\mu';w)-F_n(\mu;w)\ge B,\qquad
B=.640s+.007\mu([0,.19])+.015\mu([1.28,3.24]). \tag{1}
$$
The new measure is realizable and has mass one. Thus for any $w$ as above exceeded or attained by all six scores of the input,
$$
V(R_3)\ge \min_{n\in J} f_n(\mu')\ge w+.01187B. \tag{2}
$$
The first inequality uses the previously established six-rank reduction. No assumption that the input is optimal is needed. For a maximizer, take $w=V(R_3)$ from the prior bounds. Hence $s=0$ and the outer masses vanish. The same construction with slightly larger outer intervals, proved below, gives
$$
\operatorname{supp}\mu\subset[.191,1.279]\subset(.19,1.28)
$$
for every maximizer, including non-atomic ones. This is an assertion about where impedance can change, not where density is positive.

**Consequence for the four-site obstruction.** If all the mass in $(.19,1.28)$ is on the four sites $Y_i$, the only profile attaining all six thresholds at $w=v$ is the reference. Indeed (1) gives strict improvement if $B>0$, contradicting Proof.md for the resulting four-site profile. If $B=0$, apply that result directly. In particular one can allow arbitrarily many added sites or continuous changes anywhere in the two excluded outer regions. This does not settle the case of another site inside the remaining window.

More generally, choose **any** transport of the original inner mass to the four reference sites with total integral of absolute displacements $D_1$. Add the anchor masses obtained from the outer and unused parts to the resulting four masses $p_i$. Then a competitor with all six $f_n\ge v$ must have
$$
.01\sum_i(P_i-p_i)_+ + B\le 4e^{2T} D_1. \tag{3}
$$
Indeed, apply the Lipschitz estimate from Proof.md to $\mu'$ and its projection, and apply the fixed-site phase deficit to the projection. Equality is impossible in (3) when all six original tests are strict.

## Proof of the relocation theorem

For finite measures of finite support let $g_n(x)$ be the partial derivative of $F_n$ in the direction of an added mass at $x$, holding all other masses fixed. It is well-defined at existing sites because same-site transfer maps form a one-parameter group. During the proof it is convenient to allow formal finite transfers at any ordered sites in $[0,3.24]$, independent of the terminal optical length. All comparisons are between the signed phase expressions. Only the initial and final profiles need physical realizations.

For $t=nw$, put
$$
K_t(x)=\sin(2x)+\sin(2tx)/t,
$$
$$
A_t(x,z)=\sin(2a)\cos(2b)-\sin(2ta)\cos(2tb)/t,
\qquad a=\min(x,z),\quad b=\max(x,z).
$$
At zero mass the insertion gradient is $K_t(x)$ and its derivative in a further direction $\delta_z$ is $2T A_t(x,z)$. Indeed differentiating the jump formula in Proof.md twice gives, for the phase $d/T$ at frequency $t$ with sign $\sigma$, the first derivative $\sigma\sin(2tx)$ and the second derivative $2T\sin(2ta)\cos(2tb)$, including $a=b$. The sign cancels in this second derivative.

Taylor expansion along $r\mu$, $0\le r\le1$, gives
$$
\left|g_n(x)-K_t(x)-2T\int A_t(x,z)\,d\mu(z)\right|
\le (1+1/t)M_*/2.
$$
Here
$$
M_* = 2\int_0^1(1-r) T^2(e^{2rT}+3e^{4rT}+2e^{6rT})\,dr < .05523.
$$
This follows from the third derivative argument in Proof.md: at mass at most $r$ all products have norm bounded by $e^{rT}$ and the terminal norm is at least $e^{-rT}$. The derivative factors remain $T$. The two integrated mass directions have total variation at most one. For a rigorous upper bound on $M_*$ the verifier uses 256 equal subintervals, integrating $2(1-r)$ exactly and bounding the increasing factor at each right endpoint.

For a probability $q$ on target sites $X_i$, write $D_t(x,z)=K_t(x)+2T A_t(x,z)$. It suffices to check
$$
\sum_i q_i D_t(X_i,z)-D_t(x,z)> b+(1+1/t)M_* \tag{4}
$$
over each source interval in $x$ and all $z\in[0,3.24]$. Indeed $A_t(x,0)=0$, so one may complete $\mu$ to a probability at $z=0$ **in this affine approximation**. Integrate (4) in $z$ and subtract the Taylor errors. The result is
$$
\sum_i q_i g_n(X_i)-g_n(x)>b.
$$
At $x=0$ the exact insertion derivative is zero for both phases because the initial angle is zero. Consequently for adding unused mass, the same check with $x=0$ needs only half the remainder on the right. Integrating these uniform derivative inequalities along the chord from $\mu$ to $\mu'$ proves (1). The path always has nonnegative masses and total mass at most one.

At the terminal measure every site is at most $1.28<\pi-T$, and the new length is $L'=\pi-d_D(\mu')\ge\pi-T$. To realize this measure take $w_0(y)=\exp(2T\mu'([0,y]))$ for $0\le y\le L'$, set $c'=\int_0^{L'}dy/w_0(y)$, and recover reverse physical distance by $x(y)=\int_0^ydu/w_0(u)/c'$. Reflect the density $w_0^2$ about the midpoint. The ground terminal phase is exactly $\pi$, with the first label by the phase bound. At $nw$, the terminal mixed phase lies at least $nwTB$ below its target. Its derivative in relative frequency is positive and bounded by $(\pi+T)e^{2T}$ as in Proof.md. Hence
$$
f_n(\mu')\ge w+\frac{wT}{(\pi+T)e^{2T}}B\ge w+.01187 B.
$$
This proves (2).

For general measures approximate each transported part by finite measures separately, preserving its total mass and source interval. All relevant phase corrections converge by the displacement bound in Proof.md, or the equivalent first-order system for the physical solution in optical coordinates. The same bound, applied to an inserted mass $h$ first at $x$ and then at $x'$, divided by $h$ and passed to zero, gives $|g_n(x)-g_n(x')|\le4e^{2T}|x-x'|$ for finite supports. When insertion would exceed the mass bound, the same derivative follows from the bound at total mass $1+h$ and then the limit. Since $4e^{2T}<4.8$, the gains $.007$ and $.015$ persist as $.002$ and $.010$ on $[0,.191]$ and $[1.279,3.24]$ respectively. Repeating the previous comparison with these enlarged regions proves the support statement, including the possibility of accumulation at the indicated boundaries.

## Certified constants and replay

Run `python -B relocate.py` in the same directory as fixed.py after the event verification. All arithmetic in the inequalities uses Arb enclosures. Each $t$ is enclosed over the entire stated range of $w$.

Use a grid of spacing $.01$ in both $x$ and $z$ to check (4). Across $x=z$, the first derivatives of $A_t$ are continuous: the one-sided derivative jumps of the two terms cancel. The absolute pure second derivatives on each side are at most $4(1+t)$. These bounds also hold for the Lipschitz constants of the first derivatives in each variable separately. Thus the expression on the left of (4) has pure second derivative bounds $4(1+t)(1+2T)$ in $x$ and $4(1+t)4T$ in $z$. Bilinear interpolation costs at most their sum times $.01^2/8$. No $x$ allowance is needed for the unused-budget row. At each grid value of $z$ the code bounds the maximum of the source expression over the indicated grid range in $x$, verifies the difference with the target, and includes both the Taylor and interpolation errors. Thus the finite checks extend to the continuum.

Each data row printed by relocate.py gives the source endpoints in hundredths, the distribution among the four sites in thousandths, the guaranteed gain in thousandths and a computed lower enclosure. The last two rows add a fifth possible target $.55$ and send the entire source there. Other certified options include gains $.235$ on $[0,.10]$, $.090$ on $[0,.15]$, $.025$ on $[0,.18]$, $.060$ on $[1.30,3.24]$ and $.155$ on $[1.36,3.24]$. These alternatives can be used together on disjoint source pieces by linearity of the derivative in the transport direction. Each source piece may use just one row. All chosen moves must leave a realizable final support below $\pi-T$ to invoke (2).
