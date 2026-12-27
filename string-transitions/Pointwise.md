# A six-test criterion for each competitive string


### Setting

Let $-u''=t^2\rho u$ on $[0,2]$ have Dirichlet endpoints. Reflect a nonincreasing measurable density on $[0,1]$ across $1$, with $1\le\rho\le R$. Use equality a.e. and one-sided traces. Write $t_n$ for the increasing frequencies and $c=t_2$ for the half-Dirichlet ground frequency. Set
$$
 I=\{3,5,7,\ldots\},\quad J=\{5,7,11,13,23,25\},\quad
 f_n=\frac{t_n}{nc},\qquad F=\inf_{n\in I}f_n,\qquad M=\min_{n\in J} f_n .
$$
We work in the closed contrast window
$$
 {\cal W}=[1.431121215,\exp(4\cdot.08961456)],\quad
 T=(\log R)/4,\quad v_0=.51228065,\quad u=.51228091 .
$$
The argument in Window.md proves $\max F=\max M=:V$ with equal maximizing sets. The new cap in cap/Proof.md gives $V<u$. The exact third local event $R_3$ lies inside this window. It and its reference score $v_*$ are defined by the last event equations in the main paper and enclosed again by certificate/events.py. In particular $v_0<v_*<u$. No global optimality of this reference is assumed.

**Theorem 1.** For every $R\in{\cal W}$ and every admissible density with $M\ge v_0$,
$$
 \inf_{n\in I\setminus J}f_n>.512281,\qquad F=M.
$$
Consequently, at $R_3$ strict improvement over $v_*$ is equivalent, profile by profile, to strict improvement in all six tests. If all are at least $v_*$ and one equals $v_*$, the result is a tie.

**Theorem 2.** Let $y=c\int_x^1\sqrt{\rho(\xi)}\,d\xi$ be reverse optical distance from the midpoint. The nonnegative measure $\mu=d_y\log\sqrt\rho/(2T)$ describes the increases toward the fixed end. Its mass is at most one. Every density of Theorem 1 has the strict lower mass bounds in the last column below. All intervals are open. Masses are fractions of available logarithmic contrast.

| Control | Transfer interval $E$ | $p$ | Optical interval $W_E$ | $\mu(W_E)>$ |
|---|---|---:|---|---:|
| m1 | (.836,1.024) | .327 | (.3778,.47258) | .3255 |
| p2 | (1.187,1.5204) | .016 | (.5533,.72078) | .0145 |
| p3 | (1.5227,1.806) | .035 | (.72115,.86358) | .0335 |
| m4 | (1.812,2.136) | .195 | (.8658,1.02858) | .1935 |
| p5 | (1.120,1.808) | .362 | (.5198,.86458) | .3605 |
| p1 | (.886,.958) | .155 | (.4028,.43958) | .1535 |
| p4 | (1.918,2.020) | .080 | (.9188,.97058) | .0785 |

The first four windows are disjoint. The row p5 contains both middle windows, and p1, p4 are nested inside m1, m4 respectively. Only disjoint bounds may be added directly. For example m1, p5 and m4 force more than .8795 of the budget into their union.

### Step 1. A small relocation for every profile above the threshold

Let $d_D$ be the ground correction and $d_-(t)$ the mixed correction after subtracting the initial antinode angle, as in certificate/Proof.md. Relative frequencies use $c$ as unit. The length is $L=\pi-d_D$, and the terminal mixed phase relative to its start is $\Theta(t)=tL+d_-(t)$. Thus $\Theta(n f_n)=n\pi/2$ at odd $n$. With $d_w=\pi-\pi/(2w)$,
$$
 F_n(\mu;w)=\big(d_D-d_w-d_-(nw)/(nw)\big)/T
$$
is a signed residual, distinct from the score $F$. Its nonnegativity is equivalent to $f_n\ge w$.

Write $s=1-\|\mu\|$, $h=\mu([1.44,3.24])$ and $b=s+h$. All optical positions are below 3.24. Remove only this high-$y$ mass, distributing it over the four fixed reference optical sites with proportions $(753,0,247,0)/1000$, and add the unused budget in proportions $(382,146,243,229)/1000$. Call the result $\nu$. The individual-row proof in certificate/Relocation.md with rows 144 to 324 and 0 to 0 of relocate.py gives at least $.185h+.640s$ improvement in each of the six residuals at $w=v_0$. The verifier encloses the whole window of $T$ while keeping the reference sites fixed. The measure is realizable since its support lies in $[0,1.44]$, below $\pi-T$. The maximum frequency derivative of the terminal phase is at most $(\pi+T)e^{2T}$, by summing plateau lengths times subsequent jump slopes. Therefore
$$
 u>V\ge M(\nu)\ge v_0+.01187(.185h+.640s),\qquad
 b<.000119. \tag{1}
$$
The factor .01187 is smaller than $v_0 T/((\pi+T)e^{2T})$. No optimality of either input or output was used. A continuous increase immediately at the midpoint is allowed. Approximate measures keeping the total rises and endpoint traces.

### Step 2. The transfer tests apply to the relocated measure

Now use $d=\pi-L_\nu$. The contrast of $\nu$ is full, and its constant part from the fixed end has optical length at least $\pi-T-1.44>\pi/2$. These are the structural inputs used in the earlier two-measure proof. The ground and mixed corrections have magnitude at most $T$, so rank 25 gives $d\ge d_{v_0}-T/(25v_0)>.0682$. Together with $d\le T$, the six lower tests yield
$$
 .07884<d<.0804. \tag{2}
$$
In this supplement the auxiliary test in ranks/Proof.md excludes $[.0682,.07532]$, the preceding cubic gap certificate excludes $[.07531,.078315]$, and dmin and dmax exclude $[.078315,.07884]$ and $[.0804,.089615]$. See Window.md. Each exclusion is a pointwise sign test for an integral required by the six scores and the stated structure. Earlier uses of maximality supplied that structure, which was supplied here by construction. No premise involving a discarded rank is used.

### Step 3. Quantitative margin for omitted ranks on the relocated profile

For $n=3$ put $w_n=.512290$, and for all other omitted ranks put $w_n=.512288$. For $n\ge51$, $51(.512288)(.07884-d_{.512288})>T$ implies $\Theta_\nu(nw_n)<n\pi/2$. For the remaining 18 omitted ranks assume $f_n(\nu)\le w_n$ in turn. Then $d\le d_{w_n}+T/(n w_n)$, so use (2) with upper endpoint reduced to
$$
 \min\{.0804,\ d_{w_n}+.089615/(nw_n)+10^{-9}\}.
$$
As $d>d_{w_n}$, the overshoot at $nw_n$ lies in $[0,T]$. In the forward transfer inequalities of cap/Proof.md append the component $-\sin(nw_n(x-d_{w_n}))$ to both sine vectors. Its integral is nonnegative by this overshoot and the nonzero terminal amplitude, with the opposite sign to a lower test. The other six arguments are unchanged at $v_0$.

The directory beyond/ verifies the resulting contradiction. For each test it uses the earlier rank controls as one Bernstein polynomial on the full spatial interval. The entrywise derivative bounds are the maxima of first and second differences times $m/W$ and $m(m-1)/W^2$ for degree $m$. The appended frequency is $nw_n$ with absolute sine bound $nw_n(\mathrm{hi}-d_{w_n})$ on the deficit axis. The ten-column rounding allowance is $1700/10^{12}$, with an additional $2\cdot10^{-8}$ times the largest corrected row sum by Window.md. The ordered spatial boxes have maximum dyadic depth 11 with two deficit subintervals, increased to 13 and three for ranks 41 and 43. Negative cyclic expectation is impossible. Hence $f_n(\nu)>w_n$ throughout the omitted list.

### Step 4. Transfer the slack back to the original profile

The total variation norm of $\mu-\nu$ is at most $2b$. At any fixed relative frequency the derivative of the phase correction with respect to an added mass is bounded in absolute value by $T e^{2T}$. Indeed, the local derivative in the jump mass is $T$ times a signed sine at the outgoing angle, and all subsequent slopes have product at most $e^{2T}$. Integrate along the chord of measures, using the ordered union of the positions for step profiles. Formal corrections make sense even at positions past an intermediate terminal length. For general measures approximate the common and differing parts separately and pass to the limit as in certificate/Proof.md. Both $|L_\mu-L_\nu|$ and $|d_{-,\mu}(t)-d_{-,\nu}(t)|$ are at most
$$
 e=2T e^{2T}\cdot .000119<.0000256 .
$$
For either profile, phase increments per unit frequency lie between $(\pi-T)e^{-2T}$ and $(\pi+T)e^{2T}$, since each free propagation length contributes times the later slopes. The increment bounds pass to monotone limits. Put $w=.512281$. Then
$$
 \frac{n\pi/2-\Theta_\mu(nw)}{n}
 \ge(w_n-w)(\pi-T)e^{-2T}-e(w+1/n)>1.3\cdot10^{-6}.
$$
It suffices to check $n=3$ and $n=9$, the smallest index in each group. The upper increment bound gives a uniform positive frequency margin after division by $(\pi+T)e^{2T}$. This proves Theorem 1 since $M(\mu)\le V<u<w$.

### Step 5. Recover actual log-density variation from the transfer measure

As in the earlier forward transfer representation, let $P_e=\delta_d+U$ and $P_o=S P$, $S=\sinh T$, be the positive measures for $\nu$, with $P$ a probability. The odd transfer law satisfies
$$
 P=\frac{T}{S}\,(y\mapsto d+2y)_\#\nu+\eta,\qquad
 \eta\ge0,\quad\|\eta\|=1-T/S. \tag{3}
$$
Indeed a single conjugation at a reverse distance $y_i$ changes the exponent length to $2y_i-L_\nu=-(\pi-(d+2y_i))$. Its coefficient for a rise of normalized mass $m_i$ is $\sinh(Tm_i)\prod_{j\ne i}\cosh(Tm_j)\ge Tm_i$. All other odd terms are positive measures. The domination passes to weak limits against continuous nonnegative functions, hence holds for measures including open intervals.

For every transfer interval $E$ in the table we prove $P(E)>p$. With $H$ the three-term cyclic average at $v_0$ from cap/Proof.md, use separate nonnegative control rows for each test. Their construction guarantees $\mathbb E H\ge0$ on three independent draws from $P$. The windows/ verifier proves the strict inequality
$$
 H(x,y,z)+\kappa\left[p-
 \frac{\mathbf1_E(x)+\mathbf1_E(y)+\mathbf1_E(z)}{3}\right]<0
$$
throughout the spatial box and (2). Taking expectations forces $P(E)>p$.

Each file with suffix .num gives the positive decimal $\kappa$. Each control file uses the quadratic spline construction of cap/Proof.md with the number of segments equal to the row count minus two. The contrast allowance of Window.md is included. Depth is at most 10, with one or two equal deficit subintervals as specified in windows.txt. For each closed cube count a coordinate only when its **entire interval** is strictly inside $E$, rounding the lower endpoint of $E$ up and the upper endpoint down to mesh indices first. The code subtracts this count times the rounded-down $\kappa$ divided by three, adding $\kappa p$ to the outward pad. It never interpolates a discontinuous indicator. The same ordered-chamber interpolation and integer comparisons as in the cap apply to the smooth part.

Finally, for $E=(l,r)$ put $W_E=((l-.0804)/2,(r-.07884)/2)$. The inverse image under (3) lies inside this window. At most $b$ new mass was added in Step 1. Thus
$$
 p<P(E)\le \nu(W_E)+1-T/S\le\mu(W_E)+b+1-T/S
 <\mu(W_E)+.0015 .
$$
This proves Theorem 2. Numerical joins, table arithmetic and strict margins are recorded by constants.py. Neither the pair comparison nor the central exclusion is used to certify any window.
