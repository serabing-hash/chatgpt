# Arbitrary central variation between the two inner sites


**Result.** Suppose a competing log-impedance increase measure is supported on
$$
[0,.19]\ \cup\ \{Y_1\}\ \cup\ [Y_2,Y_3]\ \cup\ \{Y_4\}\ \cup\ [1.28,3.24].
$$
Then the only profile reaching $f_n\ge v$ for all six ranks is the candidate. This permits any count of extra central jumps, continuous or singular central variation, arbitrary redistribution among the four sites, outer variation and unused contrast. The two external **optical** sites in the inner region are kept fixed, and no jumps between $Y_1,Y_2$ or between $Y_3,Y_4$ are covered.

**Input.** Complete the budget and move the two outer parts as prescribed in (1) of Relocation.md. The resulting measure $\eta$ has total mass one and is supported on $\{Y_1,Y_4\}\cup[Y_2,Y_3]$. It passes all six tests if the original passed them. Use the independent mass-window bounds for this relocated measure:
$$
\eta((.3778,.47258))>.325,\quad
\eta((.8658,1.02858))>.193,\quad
\eta((.5198,.86458))>.36.
$$
Consequently $\eta(Y_1)>.325$, $\eta(Y_4)>.193$ and $\eta([Y_2,Y_3])>.36$. The proof below requires only these last three lower bounds, which are also checked on the reference.

**Projection and claim.** Send the central mass at $x\le .715$ to $Y_2$ and the remainder to $Y_3$. Let $D$ denote the integral of the absolute displacement, $p$ the resulting four masses and $H=\sum_i(P_i-p_i)_+$. We show
$$
\min_n F_n(\eta;v)\le-.002H-.02D. \tag{1}
$$
Combined with Relocation.md, the original minimum is at most $-B-.002H-.02D$. Nonnegativity implies $B=H=D=0$, identifying the reference.

**Necessary motion for an unrestricted competitor.** Suppose the relocated measure of any competitor passing the six tests has the three displayed mass bounds. Project the measure in the first and second displayed windows to $Y_1,Y_4$, respectively. Project the mass in the third window to $[Y_2,Y_3]$ by clipping. Send remaining mass to a nearest point of $\{Y_1,Y_4\}\cup[Y_2,Y_3]$, breaking ties to the left. Let $E$ be the integral of the absolute displacements in this projection. The projected measure has the required three mass bounds. Use it for $\eta$ in (1) and to define $D,H$. The proof of (1) uses only the mass bounds and the restricted support, so it does not require that this projection preserves the six scores. By the displacement bound in Proof.md the original competitor necessarily satisfies
$$
B+.002H+.02D\le4e^{2T}E,
$$
strictly if all six tests improve. In particular $E=0$ forces the reference, while a positive $E$ leaves a quantitative condition to check.

## A common weight for two comparisons

Write $S=\{i:p_i<P_i\}$. If $p=P$, use $S=\{1\}$ for the spatial comparison and omit the mass comparison. Otherwise $S$ is a nonempty proper subset. Use the convex combination $Q=\sum_n q_n F_n$ with weights from row $\sum_{i\in S}2^{i-1}$ of innerq.txt divided by the row sum. Throughout, $n$ ranges over the six ranks in increasing order.

First, on the four-site simplex with the stated three mass bounds, central.py proves that $\partial_i Q-\partial_j Q>.002$ for each $i\in S,j\notin S$. Integrating along the chord from $P$ to $p$ proves $Q(p)\le-.002H$. To check this, write a mass vector as
$$
(.325,0,0,.193)+.36(0,h,1-h,0)+.122u,
$$
where $0\le h\le1$ and $u$ is any probability on the four sites. This parametrizes the closed mass constraints. Use denominator $N=9$ for both $h$ and $u$. The unbiased rounding in Proof.md applied to $u$, and ordinary unbiased neighboring rounding for $h$, give root mean square error in the mass $\ell^1$ norm at most $(.36+2\cdot.122)/N$ by the triangle inequality in $L^2$. For a derivative difference the Taylor allowance is $M(1+1/(5v))$ times the square of this bound by Proof.md. The verifier checks all 2,200 resulting lattice pairs.

Second, fix any intermediate measure $\nu$ on the chord from $p$ to $\eta$, and write $g(x)$ for the insertion derivative of $Q$ at $\nu$. For each $x$ in the central interval and its assigned anchor $y$, we claim
$$
g(x)-g(y)\le-.02|x-y|. \tag{2}
$$
This is uniform on the entire class with the three mass bounds, including each endpoint of the chord. Integrating against the displaced mass and then along the chord gives $Q(\eta)\le Q(p)-.02D$, proving (1). For finite supports these are ordinary derivatives. Approximate the two central parts separately by finite measures preserving their respective total mass and assigned anchor, keeping the outer anchors fixed. The uniform estimates pass to the limit by the displacement bound of Proof.md. In particular no derivative in a space of arbitrary measures is required.

## Proof of the spatial estimate

For finite supports, $g$ is continuous and piecewise smooth. In a complementary interval the insertion derivative of $d/T$ in the phase of sign $\sigma$ at frequency $t$ is $\sigma\sin(2\theta)\prod B_k$ with the product over subsequent jumps and $\theta=tx+d_{\rm before}$. The subsequent jumps are evaluated with zero mass at $x$, so they are independent of $x$ within this interval. The spatial derivative is $2t\sigma\cos(2\theta)\prod B_k$. After removing the factor $2t$, this has the same third-partial estimate as in Proof.md. Indeed replace the insertion generator by the one with its phase angle shifted by $\pi/4$, so the sine becomes the cosine. This remains an orthogonal conjugate of $\operatorname{diag}(-\sigma,\sigma)$ of norm one. At zero insertion mass the downstream maps are unchanged. In $F_n$ the ground frequency is one and the mixed derivative divides by $t$. Thus by the Taylor estimate of Relocation.md the derivative $g'(x)$ differs by at most $2M_*<.11046$ from the derivative of
$$
\int\sum_n q_n D_{nv}(x,z)\,d\nu(z).
$$
The factor is $2(M_*/2)$ for each of the two phases. This is used away from atoms and then integrated, so the same $.11046$ applies to the normalized difference $(g(x)-g(y))/|x-y|$ for $x\ne y$.

For the affine approximation set
$$
L(x,z)=\sum_n q_n\frac{D_{nv}(x,z)-D_{nv}(y,z)}{|x-y|}.
$$
Write $L$ as the signed average of the first spatial derivative on the segment from $y$ to $x$. With $C=4(1+25v)$ its Lipschitz constants in $x$ and $z$ are at most $C(1+2T)/2$ and $2TC$, respectively. Indeed the pure and mixed second partials of $A_t$ are bounded by $4(1+t)$ on each side of the diagonal and the first derivatives agree there. The factor one half comes from integrating the interpolation parameter on the segment.

Use $N_x=48$ midpoint cells on each side of the split $.715$ and $N_z=64$ midpoint cells over the full central interval. For fixed $x$, take the values $a_1=L(x,Y_1),a_4=L(x,Y_4)$ and maximum $m$ on the central $z$ mesh. The probability and three mass bounds imply the following upper test at each $x$ midpoint:
$$
.325a_1+.193a_4+.36m+.122\max(a_1,a_4,m)+.11046
+C\left(\frac{(1+2T)\max(.715-Y_2,Y_3-.715)}{4N_x}
+\frac{2T(Y_3-Y_2)}{2N_z}\right).
$$
The expression is strictly below $-.02$ for every row on both sides, so (2) follows. Both assignments are checked at the common split by continuity. The test includes the whole spatial interval, not just the sampled sites.

## Replay

Follow the event, fixed-site and relocation verification first, and the independent window-mass checks in the parent supplement. Run `python -B central.py` with python-flint 0.9.0 to verify the two conditional comparisons. The solver that suggested the rows is unnecessary. This result leaves the unrestricted six-rank global optimum unresolved.
