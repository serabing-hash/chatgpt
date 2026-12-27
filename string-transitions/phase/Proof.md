# A positive quadratic bound on the entire support interval

Use the exact third event in the Transitions certificate. On each half measured from its midpoint, let $x=c(1-x_{\rm phys})$ with that design's own $c=t_2$. Write $X_i=c_*s_i$ for the reference jump locations in increasing order, $X_0=0$, $X_5=c_*$. Set $L=.358$, $H=.973$, $b=X_4$. Assume the competing density $\rho$ rises from 1 to $R=R_3$, satisfies the mass windows of Pointwise.md, and has optical variation supported in $(.358,1.012)$ as in the multiplier theorem. Such hypotheses are available for every global maximizer. Between the midpoint and the first variation $x$ equals optical distance $y$. Since $dx/dy=1/\sqrt\rho$, the variation ends by
$$
 .47258+.392R^{-.3255/2}+.14742R^{-.686/2}<H
$$
using the disjoint windows m1 and p5. The reference also has all its variation in $(L,H)$. Continue both densities by $R$ to the right if necessary.

Put $h=\rho-\rho_*$, $e=\int_L^H h$, and
$$
 Z(x)=\int_L^x h-e\,\mathbf1_{x>b},\qquad s^2=\int_L^H Z^2.
$$
For indices $0,5,7,11,13,23,25$ use relative frequencies $t_0=1$, $t_n=nv_*$ otherwise. In each row take the real reference solutions of $U''=-t^2\rho_*U$ and the same equation for $W$, with data
$$
 (U,U'/t)(c_*)=(0,1),\qquad (W,W'/t)(c_*)=(1/\sqrt R,0).
$$
Set $A=U^2$, $B=2t\sqrt R\,UW$ rowwise. Define $N_i=\int_0^{c_*}((U_i'/t_i)^2+\rho_*U_i^2)$, $g_0=-1$, $g_n=q_n N_0/N_n$ with the six positive physical event multipliers $q_n$. Finally write
$$
 \Phi_i=\int_L^H h A_i,\qquad
 Q_i=\int_L^H h(x)B_i(x)\int_L^x h(y) A_i(y)\,dy\,dx.
$$

**Bound.** For $p_7,p_{11},p_{13},p_{23},p_{25}=12,12,3,1,0$, respectively,
$$
 g^\top(\Phi+Q)+\sum_{i=7,11,13,23,25}p_i(\Phi_i-\Phi_5)^2
 \ \ge\ .03 e^2+.37s^2. \tag{1}
$$
The quadratic part after adding the two exterior terms in (2) below holds even for arbitrary $Z\in L^2[L,H]$ and $e\in\mathbb R$ in the equivalent state formulation. Monotonicity and the windows are used to pay for those terms with the first-order loss. The bound does not by itself control nonlinear phase remainders.

## The first-order loss

Integration by parts at the reference eigenfrequencies gives $N_i=2\int\rho_*U_i^2$. The exact reference contact equations therefore imply that
$$
 D(x)=-\int_{X_j}^x g^\top A
$$
is independent of the chosen $j\in\{1,2,3,4\}$, vanishes at the four sites and has $D'(X_j)=0$. In addition $D''(X_3)=0$ by the event equation. Indeed the eigenmodes in the physical normalization are the above $U_i$ up to factors of squared magnitude $2c_*/N_i$. Reversal changes the orientation of the integral, preserving equality between contact values.

The script gap.py verifies $D>0$ off these sites on $[L,H]$ and the strengthened exterior bounds
$$
 D(x)\ge 75(R^{.446}-1)(X_1-x)^3/3\quad(x<X_1),\qquad
 D(x)\ge 45(R-R^{.686})(x-b)^3/3\quad(x>b).
$$
In the left exterior, $y\le\sqrt R X_1<.5198$, hence the mass of $d\rho$ there is at most $R^{.446}-1$ by p5 and m4. In the right exterior $y\ge b>.86458$, giving at most $R-R^{.686}$ by m1 and p5. On the left, $Z(x)=\int (x-z)_+\,d\rho(z)$, and on the right $Z(x)=\int (z-x)_+\,d\rho(z)$. Cauchy–Schwarz on each exterior followed by integration in $x$ gives
$$
 g^\top\Phi=\int D\,d\rho\ \ge\
 75\int_L^{X_1}Z^2+45\int_b^H Z^2. \tag{2}
$$
The equality follows by integration by parts, since the reference measure is concentrated on the zero set of $D$.

For the gap check each interior plateau is divided at its midpoint. Expand at the nearest reference site in $d=|x-X_i|$ through order 32. Divide by $d^2$ at ordinary sites or $d^3$ at the flat one after subtracting the cubic lower bound wherever required. All omitted lower coefficients vanish exactly by the contact equations. On a constant level $r$, $A^{(n+2)}=-4rt^2 A^{(n)}$ for $n\ge1$. Therefore the absolute value of the order 32 derivative anywhere on this plateau is bounded by $|A^{(32)}(X_i)|+2\sqrt r\,t|A^{(31)}(X_i)|$. Use this bound divided by $33!$ for the Taylor remainder of the integral, weighted by $|g_i|$ and summed over modes. Each divided polynomial with its remainder interval is positive on all 2,048 closed cells of its distance interval.

## A state formulation of the quadratic part

Use columns $C=-A'$, $D_1=-(g_iB_i')_i$, $C_b=A(b)$, $D_b=(g_i B_i(b))_i$. Starting with $S(L)=0$, propagate
$$
 S'=C Z,\qquad S(b+)=S(b-)+C_b e.
$$
Then $S(H)=\Phi$. Integration by parts gives
$$
 g^\top Q=\int_L^H \big[K Z^2+Z D_1^\top S\big]\,dx
      +e D_b^\top S(b-)+\tfrac12 e^2 D_b^\top C_b,\qquad
 K=\sum_i g_i t_i^2 A_i. \tag{3}
$$
Indeed $\int_L^x h A=A(x)Z(x)+S(x)$ away from the reset. Integrate $Z'B(A Z+S)$ on both open pieces. The coefficient of $Z^2$ becomes $(BA'-B'A)/2=t^2 A$ by the Wronskian. At $b$ the two boundary expressions differ by $eB S(b-)+e^2BA/2$. The reset introduces no physical density atom.

## Verifying positivity for all inputs

Let $P_H$ be the symmetric matrix of the penalty in (1) acting on $S(H)$. Define
$$
 k=K+75\mathbf1_{x<X_1}+45\mathbf1_{x>b}-.37,\quad
 \alpha=\tfrac12 D_b^\top C_b-.03 .
$$
Construct a piecewise polynomial symmetric matrix $P$ with $P(H)\preceq P_H$, only positive semidefinite jumps in increasing $x$ away from $b$, and
$$
 k>0,\qquad 4kP'\succeq (D_1+2PC)(D_1+2PC)^\top. \tag{4}
$$
At $b$, with $P_+=P(b+)$, the condition is
$$
 \beta=\alpha+C_b^\top P_+ C_b>0,\qquad
 P(b-)\preceq P_+-\frac{(D_b+2P_+C_b)(D_b+2P_+C_b)^\top}{4\beta}. \tag{5}
$$
Then $kZ^2+ZD_1^\top S+(S^\top P S)'\ge0$ on the open pieces by completing the square. At the reset, $\alpha e^2+e D_b^\top S(b-)$ plus the jump of $S^\top PS$ is nonnegative by (5), again by completing the square. Sum and integrate using $S(L)=0$ and (2)–(3) to obtain (1).

The checker verify.py constructs $P$ backwards on the five truncated plateaus, divided respectively into $100,520,60,165,65$ equal cells. Write $\xi=(x-x_{\rm right})/\ell$ for a cell of length $\ell$, so $-1\le\xi\le0$. Use $m=14$ and $\epsilon=10^{-6}$. On each cell choose the degree $m$ polynomial $P$ by matching the coefficients of degree 0 through $m-1$ of
$$
 4k(P'-\epsilon I)=(D_1+2PC)(D_1+2PC)^\top.
$$
Here $P'$ is the derivative in $x$. The right endpoint value is known and $k(0)>0$ in this local variable. The recurrence in ric therefore determines a symmetric polynomial for the exact event.

Enclose $C,D_1,k$ by Taylor polynomials through degree $m-1$ with an interval coefficient at $m$. For a sine or cosine combination of angular frequency $\omega=2t\sqrt r\,\ell$ in $\xi$, bound the magnitude of the remainder coefficient by $|a_m|+\omega |a_{m-1}|/m$ using its Taylor coefficients at zero. Apply this also one order lower to $C$ for the integrated coefficients in $k$. The program checks a strictly positive lower bound $k_{\min}>1$ by absolute sums. Multiply out the full residual polynomial, keeping all degrees $\ge m$. The lower degrees vanish by construction. For each entry sum the absolute bounds on these remaining coefficients. Their maximum $E$ obeys $7E<4\epsilon k_{\min}$. This yields (4) by the symmetric matrix row-sum bound. The interval remainder coefficient may depend on $\xi$ since this polynomial comparison is pointwise and no derivative of an interval approximation is used.

At each backward cell boundary, at the initial terminal penalty, and after (5), the helper down chooses a symmetric dyadic midpoint matrix minus $2^{-40}I$. It verifies the row-sum distance from the symmetric midpoint to the exact incoming target is below $2^{-40}$. Thus the directed matrix inequalities survive all interval restarts. The reset bound is $\beta>.465$. The arithmetic uses Python 3 with python-flint 0.9.0 and 146 bits. Run both scripts with assertions enabled. The exact event input lies within $10^{-24}$ of each entry of the third row of seeds.txt by the earlier event verification.
