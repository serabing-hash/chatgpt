# The best five-layer design and a certified interval of strict defeat


## 1. Result

Use the string of length 2 with Dirichlet ends, symmetric about 1, with density nonincreasing on the physical half $0<x<1$ and $1\le\rho\le R$. The positive frequencies solve $-u''=t^2\rho u$. Identify densities equal almost everywhere. For $n$ odd write $f_n=t_n/(nt_2)$ and use
$$
 F=\inf_{n=3,5,\dots} f_n,\quad
 J=\{5,7,11,13,23,25\},\quad M=\min_{n\in J}f_n.
$$
Let $V$ be the unrestricted maximum of $F$ and $B_j$ its maximum over at most $j$ constant layers on the half. A half with $j$ layers has $j-1$ interior jumps. This convention differs from the jump subscript in the earlier compression estimate. Set $R_*=R_3$ equal to the exact third event in the Transitions certificate, and $C$ equal to the score there. We use
$$
 R_*=1.431121217525174496683918\ldots,\qquad C=0.512280650612177257808467\ldots.
$$
All comparisons use the exact root. Decimal truncations are for identification.

**Theorem.** For $R_*-5\cdot10^{-14}\le R\le R_*+10^{-13}$, the continuation of the original four-jump stationary equations is the unique maximizing density among all profiles with at most five constant layers on the half, for $F$ and for $M$. Its common score is denoted by $w(R)$, with $w(R_*)=B_5(R_*)=C$. For every
$$
 R_*<R\le R_*+10^{-13},\qquad B_5(R)<B_6(R)\le V(R). \tag{1}
$$
In particular (1) holds on the closed decimal interval $[1.43112121752518,1.43112121752527]$. An unrestricted maximizer there cannot have five or fewer constant layers. It need not have exactly six. The theorem gives no comparison at $R_*$ against densities with more than four interior jumps.

The inputs for this argument are Pointwise.md, Theorems 1 and 2 and the exact event of certificate/events.py. The contact equations and their derivation are in the main paper §§2–6 and §9. There is no premise of global optimality of the reference in any layer class.

## 2. Phase test and complete domain

Start at the midpoint, use $c=t_2$, and measure $y=c\int_x^1\sqrt\rho$. Put $T=\log(R)/4$. At site $y_i$ write $2Tm_i$ for the rise of log impedance $\log\sqrt\rho$. For sign $\sigma=+1$ at relative frequency $t=1$, and $\sigma=-1$ at $t=nw$, start with phase correction $d=0$. At each ordered rise set
$$
 \theta=t y_i+d,\quad h=\sigma\tanh(Tm_i),\quad
 d\gets d+\phi,\qquad \phi=\arctan\frac{h\sin(2\theta)}{1-h\cos(2\theta)}.
$$
The rule multiplies the tangent by $\exp(2\sigma Tm_i)$, after removing the initial antinode phase in the mixed test. Write $d_+,d_-(t)$ for the results. The ground condition fixes $L=\pi-d_+$ and the residual
$$
 \Phi_n(X;T,w)=\frac{d_+-\pi+\pi/(2w)-d_-(nw)/(nw)}{T}
$$
is nonnegative exactly when $f_n\ge w$, by monotonicity of the final lifted phase $tL+d_-(t)$, whose target is $n\pi/2$. All sites in the reduced domain are before $\pi-T\le L$. Divide successive optical lengths by their respective impedances and normalize the total physical half-length to one. With full contrast the impedance scale is fixed, so the coordinates determine the density.

Any competitor in the restricted class with $M\ge w(R)>.51228065$ has four sites, one in each of the four disjoint windows of Pointwise.md. The narrower outer windows apply to the same sites. Thus in increasing order they belong to
$$
 [.4028,.43958],\;[.5533,.72078],\;[.72115,.86358],\;[.9188,.97058].
$$
If the budget is short, complete $\sum m_i=1$ at $y_1$. Each residual strictly increases since its derivative in this mass is at least
$e^{-2T}\sin(2y_1)-e^{2T}/(5w)>0$. This follows by the phase derivative through a jump, between $e^{-2Tm_i}$ and $e^{2Tm_i}$, and the absence of previous jumps. Thus only full contrast need be tested. The completed masses satisfy
$$
 m_1>.3255,\quad m_4>.1935,\quad m_2+m_3>.3605,\quad m_2>.0145,\quad m_3>.0335.
$$
Write $a=m_1$, $b=m_4$, $z=1-a-b$, $h=m_2/z$. The variables $X=(a,b,h,y_1,y_2,y_3,y_4)$ lie in the preceding position intervals times the three mass intervals $[.325,.447],[.193,.315],[.02,.94]$. Indeed $z\le .481$ and the lower bounds on the middle masses give the bounds on $h$. The slightly enlarged binary box in verify.cpp contains this entire product. It admits positive masses $a,zh,z(1-h),b$ and ordered positions. There is no fixed-site restriction.

## 3. Tracking the stationary design

In the notation of events.py let $D=R-1$, and take the third row of seeds.txt. The 17 equations consist of a 16-equation stationary system $E(Z,D)=0$ and an event function $2\pi\kappa=2\pi G''(x_{\rm flat})=0$. Here $Z$ comprises four reverse physical positions, four normalized physical masses, six multipliers and $M_0,\eta$ with $c=\pi-D\eta$, $w=\exp(DM_0/(4\pi))/2$. The first equations enforce the seven terminal conditions, equal values of $G$ at the four jumps, stationarity there and the two weight normalizations. The event location is the third site counted from the midpoint.

The verification in tube.py allows $D$ to vary within $10^{-13}+10^{-23}$ of the input midpoint. This includes the required interval by the original frozen Newton certificate. Around the first 16 seed midpoints use radius $r=7\cdot10^{-14}$ in the maximum norm. With $B$ the midpoint inverse at the center and $L_0=\sup\|I-BE_Z\|_\infty$ on this box, the code checks
$$
 L_0<.000022,\qquad
 \|BE(Z_0,D_0)\|_\infty+\sup\|BE_D\|_\infty(10^{-13}+10^{-23})<.866r.
$$
Hence the frozen Newton map is a contraction of the box into itself at every parameter. The system has an analytic solution through the event. For an approximate derivative $p$ of $Z$ the exact derivative differs from $p$ by at most $\sup\|B(E_Z p+E_D)\|_\infty/(1-L_0)$. This verifies
$$
 0<w'<.025,\quad .51228065<w<.51228091,\quad (2\pi\kappa)'>.66.
$$
All original masses and weights remain positive. The ground root satisfies $0<c<2\pi/\sqrt R$ and is the first Dirichlet root by comparison. At each mixed terminal root $|nwL-n\pi/2|+T<\pi$ fixes its label. The optical vector $X_R$ is within $10^{-8}$ of $X_*$ componentwise (the computed bound is below $2.15\cdot10^{-12}$). The strict inactive margin follows from Pointwise.md. Thus the design actually attains $w$ for both objectives.

## 4. Near the reference, a quadratic certificate

At the current $T,w$ let $A$ be the six-by-seven derivative of $\Phi$ at $X_R$. The active log scores have stationary combination with positive physical weights from the event system. Differentiating the phase target at a tie gives
$$
 \nabla_X\Phi_n=\frac{L+d_-'(nw)}{T}\nabla_X\log f_n.
$$
The prefactors are strictly positive. Dividing the physical weights by them and normalizing gives an **exact** positive null vector $q_0$ with $q_0^\top A=0$, $\sum q_{0,n}=1$. The optical parametrization is smooth with smooth inverse by §2 and simplicity. The equations from columns $0,1,3,4,5$ (zero based) and normalization form an invertible square system, verified by Arb in local.py. They recover the unique null vector. This argument is required for the two remaining equalities.

Take $\delta=X-X_R$, with $|\delta_i|\le .000019$ except for $h$, where the bound is six times as large. Choose a numerical matrix $U$ of size six by seven and use $q=q_0+U\delta$. The minimum lower bound for its entries is above .00518. By the integral Taylor formula
$$
 q^\top\Phi(X)=\tfrac12\delta^\top
  \left[U^\top A+A^\top U+\sum_n q_n\overline H_n\right]\delta ,
 \quad
 \overline H_n=2\int_0^1(1-s)D^2\Phi_n(X_R+s\delta)\,ds. \tag{2}
$$
Both the zero residual and the linear annihilation here are exact. The matrix in brackets is strictly negative definite for all the enclosed values. The code uses a floating basis only to propose a congruence, checks that its determinant excludes zero and then checks all seven positive pivots for the negative of the transformed interval matrix by elimination. The last pivot exceeds $2.06\cdot10^{-5}$. Thus at every other point in the local box at least one of the six tests is strictly negative. The proof includes the two directions in which all linear variations vanish.

## 5. The rest of the parameter box

Here only, evaluate at $T_*,C$. The binary input values of $T_*,C,\pi/2$ and $(\pi-\pi/(2C))/T_*$ are checked by constants.py against the event enclosure with relative errors below $1.3\cdot10^{-16}$. Split the seven axes at the binary anchors of verify.cpp. Their coordinate errors are below $6\cdot10^{-17}$. The 128 closed products are then bisected according to the tree generated by cover.cpp. A single integer from 0 to 6 selects the axis. Both children use exactly the same binary cut. A 7 marks a local leaf. For a local leaf the whole box lies within .0000185 of the binary anchor (six times that in $h$), so §4 applies after allowing the shift of $X_R$.

Each remaining leaf supplies seven nonnegative integers $u_i$ with positive sum. For the first six coordinates take weights
$$
 \omega_i=(u_i+u_7 q_i^{\rm aux})/\sum_{j=1}^7 u_j
$$
using the positive binary vector named q in rigorous.h. Its entries approximate $(.246616,.546477,.189236,.006889,.005197,.005585)$ and sum to within $10^{-12}$ of one. This vector is used only for linear combinations. Put $P=\sum\omega_i\Phi_i$ with the six indices in increasing order. For side lengths $b_k$, the verified upper bound throughout that leaf is
$$
 \max_{\text{vertices}} P +\tfrac18\sum_k b_k^2 \sup_{\text{box}}(-\partial_{kk}P)_+ . \tag{3}
$$
In one coordinate this follows by subtracting the straight interpolant and bounding from above by a concave quadratic with the same zero endpoint errors. Iterate through the coordinates using positivity of the linear interpolants. This proof uses only pure second derivatives, even though the function has mixed terms. In particular it permits cancellation between second derivatives of the six rows **before** taking the positive part.

The vertex computation starts with $Z=1$. Removing the rotations and a positive scale, the exact phase update at each site is
$$
 Z\gets Z-h e^{-2ity_i}\overline Z.
$$
The product changes the argument by exactly the rule of §2. The phase remains within $[-T,T]$ by the log-impedance derivative bound, so the real part is positive. This gives the vertex values by $\arctan(\Im Z/\Re Z)$.

For the derivatives write $D=d/T$, $\psi=\theta+\phi$,
$$
 B=\frac{1-h^2}{1+h^2-2h\cos(2\theta)},\qquad
 B_\theta=\frac{-4Bh\sin(2\theta)}{1+h^2-2h\cos(2\theta)},\qquad
 E=\sigma\sin(2\psi),\quad A_0=2\sigma\cos(2\psi).
$$
These are obtained from $\psi_\theta=B$ and $\psi_m=TE$. Along a single coordinate put $f=t y_i'$, $e=m_i'$, $U=f+TD'$. Since $m_i$ is separately affine in the search coordinates, the updates are
$$
 (D^{\rm new})'=BD'+(B-1)f/T+Ee,\qquad
 (D^{\rm new})''=BD''+B_\theta U^2/T+2A_0 B Ue+T A_0 E e^2.
$$
The full Hessian in §4 is the polarized form with the extra $E D^2m_i$ term. The C++ pure derivatives enclose the whole box.

**Numerical model.** Only verify.cpp and rigorous.h check the exterior tree. The floating optimizer, core.h, cover.cpp and stop.h can be removed. The checker requires IEEE 754 binary64 with round-to-nearest and separate operations. For an elementary rounded result $z$ the interval extension expands by $4\cdot10^{-16}|z|+10^{-300}$ in both directions. This covers the rounding of the elementary operation and of the expansion, since two unit roundoffs plus their products are below $2.23\cdot10^{-16}$. The absolute safeguard covers subnormals. Quantities are bounded, divisions require positive lower denominators, and compiler contraction and reassociation are disabled. Integer weights and their sum are less than $2^{53}$.

The checker uses interval polynomials. For trigonometry it subtracts $k\pi/2$ at the center, checks the magnitude below .8, and uses cosine and sine orders 20 and 21 with an added $10^{-20}$, valid by the Taylor remainder. The whole interval is included using the derivative bound one. For tanh at each endpoint, use the quotient of the sinh and cosh series through orders 13 and 12 at magnitude below .045, enlarging each by $10^{-25}$ (even $e^{.045}.045^{13}/13!$ is smaller). The arctangent series through degree 17 on $|x|<.11$ has error at most $.11^{19}/19<10^{-19}$. Polynomial operations and coefficient generation use the same interval arithmetic.

The complete traversal visits 570,958 nodes. Of the leaves 1,592 fall under §4 and 283,951 are excluded by (3). The largest exterior upper bound is below $-3.70\cdot10^{-13}$. The check requires the end of the stream and verifies the tree count. Since $\sum\omega_i<1.000001$, some row on each exterior profile satisfies $\Phi_i(X;T_*,C)<-3.69\cdot10^{-13}$.

## 6. Transporting the exclusion and proving strict defeat

Use the same normalized masses and optical sites. At fixed test frequency, $|\partial_T d|\le e^{2T}$ by the rise derivatives and their subsequent angle multipliers. At fixed $T$, $|\partial_t d|\le 2Te^{2T}\max y_i<.22$ by summing the changes of $ty_i$ at the jumps, using $|B_i-1|\le2Tm_i e^{2Tm_i}$. Also $|d|\le T$. For the unscaled residual $T\Phi_n$ the perturbation due to contrast at fixed score is bounded by
$$
 C_T|\Delta R|,\qquad C_T=.175e^{2(.089615)}(1+1/(5\cdot.51228)).
$$
At fixed contrast the perturbation due to changing the test score is bounded by
$$
 C_w|\Delta w|,\qquad C_w=\pi/(2(.51228)^2)+.22/.51228+.089615/(5(.51228)^2).
$$
The derivative of $T$ is below .175. By constants.py, $C_T/T_*<3.30$ and $(C_T+.025 C_w)/T_*<5.2$. On the left of the event the outward erosion is at most $5.2(5\cdot10^{-14})$ in event residual units. On the right $w(R)\ge C$ and a contender at $w(R)$ must pass the lower threshold $C$. Here the erosion at fixed $C$ is at most $3.30\cdot10^{-13}$. Neither reaches the exterior deficit. Together with §4 and the strict budget completion, this proves uniqueness for the entire restricted class.

Finally take a contrast strictly on the right. The continued step has $\kappa=G''(x_{\rm flat})>0$, while $G'(x_{\rm flat})=0$. Choose a new site $z_0$ nearby in a neighboring plateau where $G(z_0)>G(x_{\rm flat})$. Move a small physical drop mass from the old site to the new one. In log scores, the vector of derivatives $b$ has positive scalar product with the physical stationary probability $p$, namely
$$
 p^\top b=\tfrac12[G(z_0)-G(x_{\rm flat})]>0
$$
per unit of physical mass. By §4 the original six log-score gradients in the seven design variables have rank five. Their image is $p^\perp$. Add a simultaneous variation of the original variables realizing $(p^\top b)\mathbf1-b$. The six derivatives are now equal and strictly positive. The four original drops are positive and separated, so for a sufficiently small positive parameter the result has exactly five jumps and satisfies the density bounds. Pointwise.md, Theorem 1 ensures the full score increases too. This proves (1) without estimating the tiny improvement by subtracting numerical scores.

## 7. Consequence and limitation

The infimum of the contrasts at which $V>B_5$ is at most $R_*$. This upper bound does not exclude a strictly earlier transition.

The certificate does not imply $V(R_*)=B_5(R_*)$. A challenger there requires at least five jumps if it is a step, or can have a varying part. All numerical bounds above are deliberately local in the contrast parameter. Their endpoints are certification limits, with no assertion that the structure changes again there.

## 8. One explicit strict witness

Let $R=1.43112121752525$ exactly. The file six.txt defines an admissible half-density by **finite decimal rationals**. Read the five cuts from the fixed endpoint toward the midpoint, then the six values in the same order. The last row is only a center for a root enclosure. In particular the third cell has positive width about $4.69829954783805\cdot10^{-15}$. Rounding the table to ordinary display precision can destroy the conclusion. With $F_{\rm ex}$ its actual score, the result is
$$
 7.61446\cdot10^{-47}<F_{\rm ex}-B_5(R)<7.61447\cdot10^{-47}. \tag{4}
$$
The upper bound here is for this example. It is not an upper bound for $B_6-B_5$.

For the benchmark, witness.py repeats the 16-dimensional contraction at this exact parameter in a ball of radius $10^{-120}$ about a high precision proposal, with Lipschitz norm less than .01 and central defect below half the radius. It checks inclusion in the box of §3, so the resulting score encloses the unique restricted optimum proved above. For the competitor use the physical solution with $u(0)=0$, $d(0)=1$, $d=u'/t$. On length $h$ of density $p^2$ the update is
$$
 (u,d)\longmapsto (u\cos A+(d/p)\sin A,\ d\cos A-pu\sin A),\qquad A=tph .
$$
The signs of $u(1)$ bracket the first Dirichlet frequency $c$ by the supplied center plus or minus $10^{-86}$, below $2\pi/\sqrt R$. Denote the endpoints by $c_-,c_+$. The sign at each mixed test is read from $(-1)^{(n-1)/2}d(1)$. Write $L_p=\int_0^1\sqrt\rho\,dx$. The lifted phase from the fixed endpoint is within $T$ of $tL_p$, by the same log-impedance estimate as in §2. Since $|tL_p-n\pi/2|+T<\pi$ at each tested point, a positive sign means the test frequency lies below the $n$th frequency of the full symmetric string. A negative sign puts it above. This follows by writing the terminal derivative as a positive amplitude times the phase cosine.

Let $s_-,s_+$ be the two proposed scores $B_5$ plus the respective endpoints in (4). The lower tests at $n c_+ s_-$ pass with positive signs from 3 through 43 odd. All odd $n\ge45$ pass with a uniform score margin since $45(\pi/2-c_+ L_p s_-)>T$ implies $f_n\ge(\pi/2-T/45)/(c_+ L_p)>s_-$. The upper tests at $n c_- s_+$ are negative for all six indices in $J$. This proves (4) with direct transfer and interval arithmetic, independently of the first-variation construction of §6. The proposal routine is not used to verify the decimal data.

