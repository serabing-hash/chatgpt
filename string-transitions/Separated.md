# A separated finite test for uniqueness at the event


Use the exact $R_3$, score $C$, reference $\rho_*$ and deviation $d$ of phase/Nonlinear.md. Let $F$ be the full objective, $M$ its minimum over ranks $5,7,11,13,23,25$ alone, and $V$ the common unrestricted maximum. Equality of the maxima and their maximizing sets follows from Pointwise.md in this supplement. In particular $M(\rho_*)=F(\rho_*)=C$. No prior uniqueness is assumed.

For each integer $N\ge50$, let $W_N$ be the largest score $M$ among monotone step profiles with at most $2N+1$ interior jumps on the unit half and $d\ge3\cdot10^{-5}$. End heights can be anywhere in $[1,R_3]$. The empty maximum may be read as $-\infty$. These are finite-dimensional optimization problems on closed parameter sets. Define
$$
 U_N=W_N+\frac{.147}{N^4}.
$$

**Theorem.** For every admissible profile, with no restriction on its layer count,
$$
 F(\rho)\le M(\rho)\le V\le\max\{C,U_N\}. \tag{1}
$$
In fact, for every $N\ge50$,
$$
 \text{if any distinct profile has }F\ge C,\qquad V\le U_N . \tag{2}
$$
The exact decision criteria are
$$
\begin{aligned}
 \rho_* \text{ is the unique global maximizer}
 &\iff \exists N\ge50:\ U_N<C,\\
 V>C &\iff \exists N\ge50:\ W_N>C.
\end{aligned}\tag{3}
$$
A distinct tie at a global value $C$ satisfies neither strict criterion. The proof requires the positive error allowance in (1). No strict test in (3) is claimed to have succeeded.

## Proof

Suppose there is another profile with $F\ge C$. If $V=C$, use that profile. If $V>C$, take any unrestricted maximizer. In either case call it $\rho$. Compactness of bounded monotone profiles in $L^1$ and continuity of the six scores ensure existence. By phase/Nonlinear.md, $d(\rho)>6\cdot10^{-5}$. By support/Proof.md, the contrast is full and the physical drop probability $-d\rho/(R-1)$ lies on an interval of length below $\ell=.2$. Its first atom seen from the midpoint has probability greater than $.13$. In the reversed and scaled physical coordinate $x=c(1-\xi)$ the whole variation lies strictly inside $I=[.358,.973]$, by the mass windows and the optical-to-physical estimate at the beginning of phase/Proof.md.

Keep this atom intact at the edge of a physical interval of length $\ell$ as in support/Proof.md §4. Denote the remaining submeasure by $\nu$ of mass $m\le.87$. For $m=0$ keep the original function. For $m>0$ take $N$ equal quantiles of
$$
 .8\,d\xi/\ell +.2\,d\nu/m
$$
on that interval. Allow split atoms and zero-width cells. Each cell has width $h_i$ and mass $m_i$ satisfying
$$
 .8 h_i/\ell+.2 m_i/m=1/N,\quad
 h_i m_i\le\ell m/(.64 N^2),\quad
 h_i^4\le\ell^4/(.8 N)^4,\quad
 h_i^3m_i\le\ell^3m/(.8 N)^4 .
$$
For the last bound use $\max_{0\le u\le1}u^3(1-u)=27/256$ and $4(27/256)<1$.

Use the two-point positive quadrature of Compression.md in this supplement. Each cell matches degrees 0 through 3. Its nodes stay within its original support hull. This gives a profile $\tilde\rho$ with at most $2N+1$ jumps. In the notation and proof of support/Proof.md §4 the cost for each log score (in the adverse direction) is at most
$$
 \frac{.432}{2}\sum_i m_i h_i^3(A_0 h_i+B_0m_i)
 < \frac{.117}{(.8N)^4} .
$$
The same bound applies to the **absolute** change in $\log c$. Indeed for that single mode the Peano kernel proof uses only the ground part of $A_0$ and the same ground variation allowance $B_0$. There is no mixed-mode variation term. The retained atom is on the edge, hence never enters an open cell. Since $V<.51228091$ and $c,\tilde c\le\pi$, we obtain
$$
 M(\tilde\rho)\ge V-\frac{.147}{N^4},\qquad
 |\tilde c-c|\le\frac{.117\pi}{(.8 N)^4}. \tag{4}
$$

It remains to keep the approximation away from the reference. First freeze the scale at $c$ when comparing $\tilde\rho$ and $\rho$. There is no exterior difference in the reversed scaled coordinate. The integrated difference over each whole cell is zero by mass and first moment matching. More precisely, for each cell calculate the primitive from its own signed submeasure, including shares of split atoms. Its value is proportional, up to orientation, to the difference of two integrals of $(z-y)_+$ over the cell in the original physical coordinate $y$. Outside the cell this difference vanishes. Inside, for probability laws with the same mean the difference is at most $h_i/4$. Indeed the convex hinge lies between its supporting Jensen value in expectation and the chord interpolating the two endpoints in expectation. On an interval of width $h_i$ the maximum chord error, attained at the kink, is at most $h_i/4$. Thus the reset in the difference is zero, and the primitive is bounded in magnitude by $.432 c\max_i h_i m_i/4$.

The expression defining $d$ is subadditive as a function of the scaled difference and never exceeds its $L^1$ norm. Changing to the true $\tilde c$ therefore costs at most $.432|\tilde c-c|$ by shifting each step of $\tilde\rho$ (its last value in reverse coordinates is $R$). We conclude that
$$
\begin{aligned}
 |d(\tilde\rho)-d(\rho)|
 &\le \sqrt{.615}\frac{.432\pi\ell m}{4\cdot .64 N^2}
     +.432\frac{.117\pi}{(.8N)^4}\\
 &<\frac{.073}{N^2}+\frac{.4}{N^4}
 \le .000029264 < 3\cdot10^{-5}.
\end{aligned}\tag{5}
$$
In particular the compressed profile is allowed in $W_N$. This proves (2) by (4), and proves (1) also when the reference is the unique maximizer.

For the converse in the first line of (3), consider **all** monotone densities with $d\ge3\cdot10^{-5}$. This is a compact class. Indeed $c$ is continuous by min–max on energy balls, and rescaling changes the extended profile continuously in $L^1$ by bounded variation. The function $d$ is continuous by its triangle bound. If the reference is the unique maximizer, the maximum of the continuous $M$ on this class is strictly below $C$ by equality of maximizing sets. The resulting fixed gap dominates $.147/N^4$ for large $N$. This gives the strict test. Conversely the strict test excludes a distinct tie or gain by (2). If $V>C$, choose $N$ large enough that $.147/N^4<V-C$ and use (2). If $W_N>C$, the six-test equivalence gives $V>C$. This proves both lines.

## How to use the criterion

At $N=50$ the budget is 101 interior jumps, or at most 102 constant pieces on a half. A sufficient upper certificate is $W_{50}<C-2.352\cdot10^{-8}$. Larger $N$ reduce the necessary margin. This is a test of a **continuous parameter domain**, not of a list of 101 profiles. A certified box cover would have to reject every box by either an upper bound on $d$ strictly below the cutoff or an upper bound for one test frequency ratio strictly below $C-.147/N^4$. Coincident sites, zero jumps and endpoint degeneracies are included. A strict gain may instead be certified with a single witness satisfying six strict tests. At a nonunique maximum the two strict searches need not terminate. The proof neither produces a successful cover nor establishes optimality at earlier contrasts.

## A certified obstruction and an improved test

The margin test as written in (3) **cannot** succeed on its upper side at any $50\le N\le113$. This is a limitation of its numerical allowance, not a disproof of optimality. Define a six-layer half in physical distance from the midpoint. Its five rises occur at
$$
 .1578622490891571,\quad .2488975070141352,\quad
 .2731882593550662\pm10^{-8},\quad .3364280712824408 .
$$
Start at 1. Multiply the following shares by $R_3-1$ to obtain successive density rises:
$$
 .3294347379985429,\quad .1475527797381933,\quad
 .2505812088943523/2,\quad .2505812088943523/2,
 \quad 1-\text{sum of the preceding four}.
$$
These are exact decimals. The small middle layer has strictly positive width. The interval proof phase/obstruction.py gives
$$
 3.0009\cdot10^{-5}<d<3.0011\cdot10^{-5},\qquad
 8.96\cdot10^{-10}< C-M <8.99\cdot10^{-10}.
$$
The ground root is within $10^{-12}$ of $2.6671518526725597$. For each mixed test the script brackets the root by the two indicated normalized scores times $nc$. The transfer sends $(u,u'/t)$ across a layer of physical length $l$ and impedance $w$ by the matrix with rows $(\cos(tlw),\sin(tlw)/w)$ and $(-w\sin(tlw),\cos(tlw))$. The fixed initial vector is $(0,1)$ for the ground test and $(1,0)$ for the mixed tests from the midpoint. Terminal signs are opposite. For every bracket, $|t\sum lw-\theta_{\rm target}|+\log(R_3)/4<\pi/2$, with target $\pi$ or $n\pi/2$ as a phase increment. The jump-angle bound (absolute log-impedance change divided by two) and monotonicity of the terminal phase give the correct rank. The primitive defining $d$ is affine between successive sites and is integrated exactly there. The printed signs are directed lower and upper bounds. This proves a lower bound on $W_N$ since $d>3\cdot10^{-5}$. Now $.147/113^4>8.99\cdot10^{-10}$, which proves the obstruction. This calculation bounds the six-test score. It does not infer $F=M$ below the scope of the earlier threshold theorem.

There is a better way to choose the separated set. Replace the fixed lower cutoff in $W_N$ by
$$
 d_N=6\cdot10^{-5}-.073/N^2-.4/N^4,\qquad
 W_N^{\rm tight}=\max_{\#\mathrm{jumps}\le 2N+1,\ d\ge d_N} M . \tag{6}
$$
Inequality (5) guarantees this stricter cutoff for every compression used in (2). The compact set in the converse proof can still use the original fixed threshold, since $d_N>3\cdot10^{-5}$. Hence (1)–(3) hold verbatim with $W_N^{\rm tight}$, which need not increase with $N$. The example is excluded already by $d_{50}=3.0736\cdot10^{-5}$. The obstruction just proved is for the fixed cutoff only. We have not solved the tightened continuous optimization.
