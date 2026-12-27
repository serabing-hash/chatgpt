# A narrower optical-length range at the third event

Use the definitions, identities (1)–(3), cubic test and continuum proof of the accompanying quadratic-remainder upper certificate. This supplement changes the domain and multiplier. It uses no assumed global optimality of a particular five-layer design.

Let $R$ lie in $[1.431121215,\exp(4\cdot0.08961456)]$ and assume the global maximizing score is at least $v=0.51228065$. The earlier strict-gap test gives $d>0.078315$. We prove that **$d>0.07884$** at every such maximizer. The lower-score assumption comes from the separate feasible-profile certificate at the left endpoint. The tables are evaluated at $T_+=0.08961456$. The derivative allowance in Window.md covers every parameter in this range.

Assume $0.078315\le d\le0.07884$. Use the same spatial box $[l,l+W]$, six ranks and $\alpha=0.44$ as in the upper test. Each of the 42 rows $U_i$ of blend3.txt specifies seven nonnegative multipliers and two nonnegative envelope coefficients. The eighth entry is increased when needed by the same continuum test of (3). Use forty equal subintervals of the spatial box. On interval $i=0,\dots,39$ take the quadratic Bernstein polynomial with control rows
$$
 (U_i+U_{i+1})/2,\quad U_{i+1},\quad (U_{i+1}+U_{i+2})/2 .
$$
At the leftmost and rightmost exterior ends replace the respective average by the exterior control itself. This defines a continuous row. Nonnegativity and (3) follow by convex averaging. The same expectation argument forces the cyclic average to have nonnegative expectation.

The verifier proves its strict negativity. It uses the two $d$ endpoints, adding the uniform second-order interpolation error. For the multiplier derivatives on each segment, the first and second differences of its three controls are multiplied respectively by $2\cdot40/W$ and $2(40/W)^2$. Compute the same Hessian bounds as in the upper certificate for a single unsymmetrized term on each segment. For a triple of segments, average these three allowances with upward rounding, since each segment supplies the multiplier of one cyclic term. The initial cubes align with the multiplier segments. Sorted-chamber interpolation applies on each cube and every dyadic descendant. The fixed-point rounding bounds and integer comparison are unchanged. Use the per-segment bounds in the acceptance test. The printed preliminary global estimates are diagnostics only.

Finally use the separate upper certificate $V<0.512283$ and the phase bound. For every odd full-string rank $n\ge51$,
$$
 f_n\ge (\pi/2-T/n)/(\pi-d)>(\pi/2-T/51)/(\pi-0.07884)>0.512283.
$$
The direct rank tests in ranks/Proof.md further reduce the list. Run `sh run.sh` with the same prerequisites as the upper certificate.
