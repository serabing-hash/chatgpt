# An all-profile comparison and a certified exclusion neighbourhood


## 1. Precise statement

For $-u''=\tau^2\rho u$ on $[0,2]$ with Dirichlet endpoints take $1\le\rho\le R$, symmetric about $1$ and nonincreasing on $[0,1]$, up to equality almost everywhere. There is no restriction on smoothness, layer count or use of the contrast. Let $\tau_n$ be the increasing frequencies, $c=\tau_2$ and $F=\inf_{n\ge3,\ n\ {\rm odd}}\tau_n/(nc)$. Use the **exact** third event $R=R_3$ of the main paper, $R\simeq1.43112121752517449668$, its five-layer stationary reference $\rho_*$, $C=F(\rho_*)\simeq.51228065061217725781$ and $c_*=\tau_2(\rho_*)$. The prior event certificate, contact equations, reference score and mass windows are inputs. No unrestricted optimality is assumed.

Reverse and scale each profile independently. Write $r(x)=\rho(1-x/c)$ on $[0,c]$ and $r(x)=R$ between $c$ and $\pi$. Define $r_*$ with its own scale. Rayleigh comparison gives $\pi/\sqrt R\le c\le\pi$. Set
$$
 I=[L,H]=[.358,.973],\quad b=X_4,\quad h=r-r_*,\quad e=\int_I h,\quad u=|e|,\quad E=\int_{[0,\pi]\setminus I}|h|,
$$
$$
 Z(x)=\int_L^x h(z)\,dz-e\,\mathbf1_{x>b},\qquad
 s=\|Z\|_{L^2(I)},\qquad d=\sqrt{s^2+(u/3.5)^2}+E .
$$
The $X_j$ are the four successive rises of $r_*$, with $X_j=c_*z_j$ for the first four entries of the exact event vector $z$ in verify.py.

**Theorem.** Equations (8)–(9) below give a signed bound for all profiles. Its following consequence has a definite sign regardless of layer count:
$$
 d\le6\cdot10^{-5}\quad\Longrightarrow\quad C-F\ge .003d^2. \tag{1}
$$
If also $F\ge v_0=.51228065$, the right side improves to $.003(d^2+E)$. Equality $F=C$ here forces $\rho=\rho_*$ a.e. Any distinct tie or improvement requires
$$
 \|\rho-\rho_*\|_{L^1(0,1)}>2\cdot10^{-5}. \tag{2}
$$
The error terms in the all-profile estimate need not be small far from the reference. These statements alone do not prove global optimality.

## 2. Quadratic input

Write $J=\{5,7,11,13,23,25\}$, $J_0=J\cup\{0\}$, $t_0=1$, $t_i=iC$ on $J$, and $\omega_i=t_i\sqrt R$. Here $t_i$ is a test in units of that profile's own $c$. Use $U,W,A,B,\Phi,Q,N,g,p$ of Proof.md with $V=U'/t$, $Y=W'/t$ in each row and $p_5=0$. At $c_*$ the columns are $(0,1)$ and $(1/\sqrt R,0)$. Continue the reference solutions with density $R$. Then
$$
 g_0=-1,\quad g_i=q_i N_0/N_i>0\ (i\in J),\qquad \sum_{J_0}g_i=0.
$$
Indeed the weighted sum of $V_i^2+r_* U_i^2$ is constant, since the changes are $(g^\top A)\,dr_*=0$ by the exact contacts. Its integral to $c_*$ is zero since the positive $q_i$ sum to one. Its value at $c_*$ is $\sum g_i$.

For $F\ge v_0$, the quadratic certificate gives
$$
 g^\top(\Phi+Q)+\sum_{i\in J\setminus\{5\}}p_i(\Phi_i-\Phi_5)^2
 \ge .03e^2+.37s^2. \tag{3}
$$
To apply it without maximality, solely in this calculation set $r=1$ before $I$ and $r=R$ after $I$, retaining the true interior and counting both endpoint rises. The proof of (2) in Proof.md only needs bounds on the resulting mass before $X_1$ and after $b$. In the **original** optical coordinate $y(x)=\int_0^x\sqrt{r(z)}\,dz$, $y(X_1)\le\sqrt R X_1<.5198$. The disjoint p5 and m4 windows of Theorem 2 in Pointwise.md imply $r(X_1-)\le R^{1-.3605-.1935}$. Also $y(b)\ge b>.86458$, so m1 and p5 give $r(b+)\ge R^{.3255+.3605}$. These are precisely the two required bounds after clamping, including unused contrast. The clamped function need not satisfy any eigenvalue normalization. Its $Z,e,\Phi,Q$ are unchanged and the rest of that certificate uses only the reference and those inputs.

## 3. Exact comparison by angles

For each row suppress the index. At $x=0$ initialize the test solution in the competitor as the reference column $(U,V)$, Dirichlet for row 0, Neumann otherwise. Write its vector (value, derivative divided by $t$) in the reference basis with coefficient vector $P$. Variation of constants gives
$$
 P'=h M P,\qquad P(0)=(1,0)^\top,\qquad
 M=\omega(-W,U)^\top (U,W),\qquad M^2=0,\quad MM'=t^2M .
$$
Use $UY-VW=-1/\sqrt R$. Put $\alpha=\arg(P_1+\mathrm i P_2)/\omega$, lifting from zero. With $U_\theta=U\cos\theta+W\sin\theta$, $V_\theta=V\cos\theta+Y\sin\theta$,
$$
 \alpha'=h U_{\omega\alpha}^2,\qquad V_\theta^2+r_*U_\theta^2\le1.
$$
The energy changes at fixed $\theta$ by $U_\theta^2\,dr_*$ and ends at 1.

Let $\Theta(t)$ be the competitor's phase increment on $[0,c]$ of $d_t+\mathrm i\sqrt R\,u_t$, with $d_t=u_t'/t$ and pure Dirichlet or Neumann initial data. After $c$ the phase advances by $\omega(\pi-c)$. The reference advances by $\omega(\pi-c_*)$ after its own endpoint. Comparing at $\pi$ gives
$$
 \alpha_0(\pi)=c_*-c,\qquad
 S_i:=\alpha_i(\pi)-\alpha_0(\pi)=\frac{\Theta(t_i)-i\pi/2}{\omega_i},\quad i\in J . \tag{4}
$$
Indeed row 0 increments are $\pi$ and mixed increments at the indexed roots are $i\pi/2$ by zero counting. The terminal angle difference is the coefficient angle by the columns at $c_*$ followed by constant rotation. This holds for continuous lifts by interpolating the physical densities from the reference, since the ground scale, extended profiles in $L^1$ and phases vary continuously.

Differentiating the first-order system in $t$ and integrating its determinant with the solution gives
$$
 \Theta'(t)=\sqrt R\frac{\int_0^c (d_t^2+r u_t^2)\,dx}{d_t(c)^2+R u_t(c)^2}
 \in[\sqrt R c/R,\sqrt R c].
$$
Indeed $d_t^2+r u_t^2$ increases weakly and $(d_t^2+r u_t^2)/r$ decreases weakly, including a possible last rise to $R$. This follows first on monotone steps and then by $L^1$ approximation. Let $M_0=\max_{i\in J} S_i$. Compare its maximizing row to its root $\tau_i/c$ by the mean value theorem. For $M_0\ge0$ we have $C-F\ge CM_0/c$, and for $M_0<0$ we have $C-F\ge CR M_0/c$. Hence
$$
 C-F\ge \min\{.16M_0,.29M_0\}. \tag{5}
$$

## 4. A nonlinear remainder controlled by the primitive of the density difference

On $I$ set $P=(1+ZM)G$ with 1 denoting the identity. Differentiating and using nilpotence gives
$$
 G'=(-Z M'+t^2 Z^2M)G,\qquad G(b+)=(1+eM(b))G(b-).
$$
Realize the reset as a unit interval of flow with constant generator $eM(b)$. Off $I$ use $G=P$. The terminal angle of $G$ agrees with that of $P$ even for lifts, by continuous deformation $h\mapsto\lambda h$ from zero. In this section $X$ denotes the angle of $G$ divided by $\omega$. With $\theta=\omega X$ its equation is $X'=f(X)+k(X)$, with coefficients also depending on position.

| Segment | $f$ | $k$ | Bound $f_0$ on $\lvert f\rvert$ | Bound $k_0$ on $k$ |
|---|---|---|---|---|
| Interior | $-2tZ U_\theta V_\theta$ | $t^2Z^2U_\theta^2$ | $t\lvert Z\rvert/\sqrt{r_*}$ | $t^2 Z^2$ |
| Reset | $eU_\theta(b)^2$ | 0 | $u/R$ | 0 |
| Exterior | $hU_\theta^2$ | 0 | $\lvert h\rvert$ | 0 |

The energy bound at $b$ uses its right level $R$. Each angular dependence is a constant plus a sinusoid of twice the angle. Thus $|f'|\le2\omega f_0$, $|f''|\le4\omega^2 f_0$, $|k'|\le\omega k_0$ for derivatives in $X$, since $0\le k\le k_0$. Denote cumulative integrals of $f_0,k_0$ by $\mathcal A,\mathcal B$. Their terminal bounds are
$$
 a_i=u/R+t_i\sqrt{.511}\,s+E,\qquad b_i=t_i^2s^2,
$$
by Cauchy–Schwarz and $\int_I r_*^{-1}<.511$. Define $X^{[1]}=\int f(0)$ and $X^{[2]}=\int(f'(0)X^{[1]}+k(0))$ cumulatively. Then
$$
 |X|\le\mathcal A+\mathcal B,\qquad
 |X-X^{[1]}|\le\mathcal B+\omega(\mathcal A+\mathcal B)^2.
$$
For the second-order remainder integrate
$$
 (2\omega\mathcal B+4\omega^2(\mathcal A+\mathcal B)^2)d\mathcal A
   +\omega(\mathcal A+\mathcal B)d\mathcal B.
$$
This majorant follows by Taylor's inequality. Use $\int(2\mathcal B\,d\mathcal A+\mathcal A\,d\mathcal B)\le2a_i b_i$. The respective terminal errors after first and second order are bounded by
$$
 D_i=b_i+\omega_i(a_i+b_i)^2,\quad
 T_i=2\omega_i a_i b_i+\tfrac12\omega_i b_i^2+\tfrac43\omega_i^2(a_i+b_i)^3 . \tag{6}
$$
The first coefficient is $\Phi_i+\int_{I^c}h A_i$. The purely interior second coefficient, including the reset, is $Q_i$. To see both identities, scale $h$ by $\lambda$ and differentiate the ungauged scalar equation twice at zero (divide the second derivative by two). Its terminal value equals that of the transformed equation for every $\lambda$. Set the exterior perturbation to zero for the pure interior identity. The remaining second-order terms are bounded by $2\omega_i a_i E$ since the integral over ordered pairs with either argument exterior, against $d\mathcal A\,d\mathcal A$, is at most $a_i E$.

## 5. Exterior control and the signed inequality

Set $\chi=.03$ when $c\le c_*+.1$, and $\chi=-1$ otherwise. Then
$$
 \int_{I^c}h\,g^\top A\ge\chi E. \tag{7}
$$
Indeed $|g^\top A|\le1$. On the left $h\ge0$ and $g^\top A>.03$. On the right $h\le0$, $|h|$ decreases weakly and is zero after $\max(c,c_*)$. For $H\le x\le c_*+.1$ we have $\int_H^x -g^\top A\ge .03(x-H)$. Apply this to the superlevel intervals of $|h|$ and integrate in height. The numerical checks enclose the left density and right negative density through 1.04 on whole closed cells. Further right use the primitive
$$
 \sum_{i\in J_0}\frac{g_i\sin(2\omega_i(x-c_*))}{4R\omega_i}
$$
of $-g^\top A$, since $\sum g_i=0$.

Write $\Delta_i=\Phi_i-\Phi_5$, $r_i^{\rm gap}=M_0-S_i\ge0$, $\sigma=\sum_{i\in J}g_i r_i^{\rm gap}$. For $i\in J'=J\setminus\{5\}$ we have
$$
 |\Delta_i|\le k_i=u/R+(t_i+t_5)\sqrt{.511}\,s,\qquad
 |\Delta_i|\le r_i^{\rm gap}+r_5^{\rm gap}+D_i+D_5+E .
$$
The first uses the difference of reset coefficients ($0\le A_i(b)\le1/R$) and the interior bound. The second uses (4), (6) and $|A_i-A_5|\le1$ on the exterior. If $0\le z\le k$ and $z\le w+\delta$ with $w,\delta\ge0$, then $z^2\le w^2+2k\delta$. Therefore
$$
 \sum_{J'} p_i\Delta_i^2\le\sum_{J'}p_i(D_i+D_5+E)^2+\beta\sigma,\qquad
 \beta=\max\left\{\frac{2\sum_{J'}p_i k_i}{g_5},\max_{J'}\frac{2p_i k_i}{g_i}\right\}.
$$
Now $M_0=\sum_{J_0}g_i\alpha_i(\pi)+\sigma$, $0\le\sigma\le2\max_{J_0}(a_i+b_i)$ by the spread of the six terminal angles in scaled units. Combining (3), (6) and (7) yields $M_0\ge\mathcal L$ for $F\ge v_0$, with
$$
\begin{aligned}
 \mathcal L={}&.03e^2+.37s^2+\chi E
   -\sum_{J_0}|g_i|(T_i+2\omega_i a_i E)\\
 &-\sum_{J'}p_i(D_i+D_5+E)^2
   -2(\beta-1)_+\max_{J_0}(a_i+b_i).
\end{aligned}\tag{8}
$$
For every admissible density, including $F<v_0$, this proves
$$
 \boxed{\ C-F\ge\min\{C-v_0,\ .16\mathcal L,\ .29\mathcal L\}\ }. \tag{9}
$$
This is an all-profile bound with an explicit error. Its right side may be negative. When $F\ge v_0$ omit the first argument.

## 6. Certified constants and separation

Write $\delta=6\cdot10^{-5}$ and assume $d\le\delta$. Put
$$
 \ell_i=\sqrt{(3.5/R)^2+.511t_i^2},\quad
 K_i=\sqrt{(3.5/R)^2+.511(t_i+t_5)^2}.
$$
Cauchy–Schwarz gives $a_i\le\ell_i d$, since $\ell_i\ge1$, and $k_i\le K_i d$. Hence $|c-c_*|\le a_0+b_0<.1$ by (4), and $\chi=.03$. Define
$$
 A_i^+=\ell_i+t_i^2\delta,\quad
 D_i^+=t_i^2+\omega_i(A_i^+)^2,\quad
 T_i^+=2\omega_i\ell_i t_i^2+\omega_i\delta t_i^4/2+4\omega_i^2(A_i^+)^3/3.
$$
Thus $D_i\le D_i^+d^2$, $T_i\le T_i^+d^3$. With $P_i=D_i^++D_5^+$ the interval checker nonlinear.py gives $\beta<.38$ and
$$
 \delta\sum_{J_0}|g_i|T_i^+ +\delta^2\sum_{J'}p_i P_i^2 <.345,\qquad
 2\delta\sum_{J_0}|g_i|\omega_i\ell_i+\delta\sum_{J'}p_i(1+2\delta P_i)<.005 .
$$
Expand the square in (8) and use $E\le d$. We obtain
$$
 \mathcal L\ge .3675(d-E)^2+.03E-.345d^2-.005E
 \ge .022d^2+.024E.
$$
Equation (5) now gives (1) and the stronger competitive statement. When $F<v_0$ use $C-v_0>.003\delta^2$.

Finally $d\le B_0:=\int_0^\pi |h|$ since $|Z|\le\int_I |h|$ on both pieces and $H-L+1/3.5^2<1$. By the original angle equation $|c-c_*|\le B_0$. Write $D=\|\rho-\rho_*\|_{L^1(0,1)}$. Compare first to the reference compressed at scale $c$, at cost $cD$. Moving each reference jump from $cz_j$ to $c_*z_j$ costs its rise $(R-1)z_{4+j}$ times $z_j|c-c_*|$. The last level is $R$. With $\mu=\sum_{j=1}^4 z_j z_{4+j}$ we obtain
$$
 B_0\le (c_*+B_0)D+(R-1)\mu B_0.
$$
For $D\le.00002$ this gives $d\le B_0\le c_*D/(1-(R-1)\mu-.00002)\le2.988D<6\cdot10^{-5}$. If $d=0$, then $h=0$ a.e. by differentiation and $c=c_*$ by (4), so the physical densities agree. This proves (2).

**Verification boundary.** The argument controls every monotone measurable density by inequalities between exact functions. The finite enclosures certify coefficients and whole intervals, never a sample of candidate densities. The use of the event and mass certificates is explicit. The result does not assert $V(R_3)=C$, that $R_3$ is the first global transition, or that a competing distant maximizer exists.
