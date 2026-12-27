# Six ranks suffice at the third event

Use the terminology of the finite contrast string problem, the cubic gap certificate and the quadratic even remainder certificate. Assume

    1.431121215 ≤ R ≤ exp(4 × 0.08961456),
    v=.51228065,   u=.512283,    J={5,7,11,13,23,25}.

Suppose a feasible profile has all six ratios at least v. The program bridge.py verifies this at the left endpoint, and nesting extends it to the entire interval. Then the maximizers and optimal values for the minimum over J and the infimum over all odd ranks ≥3 coincide. Every maximizer has every outside score strictly greater than u, and its minimum over J is strictly below u. In particular the active ranks form a subset of J. This does not identify the maximizing profile or establish that all six are active.

## Reduction to the transfer setting

Take a maximizer of the finite objective over all monotone admissible profiles. Existence follows by compactness. Normalize c=1, set a=π/2 and d=π−L for the scaled optical length L. Write T=log R/4. Rank 25 and the phase bound imply d≥d_v−T/(25v)>.0682 where d_w=π−a/w. Also d≤T. This uses no limiting score.

For completeness, represent the drops by a probability μ including any unused mass at the endpoints. Separation of the finite active directional derivatives supplies weights q≥0 of sum one with support of μ contained in the maxima of G, where G′=g=U²−Σ q_n U_n², G(0)=0, for unit mass modes of ground and mixed type. All interior variation occurs at g=0. The energy difference E=(U′²+ρ U²)−Σ q_n[(U_n′/t_n)²+ρ U_n²] is constant by dE=g dρ and is zero by integration. At each interior drop support point,

    H=UU′−Σ q_n U_n U_n′/t_n² = −2ρ(0+) max G,
    |H−UU′| ≤ |UU′|/(5v).

These follow by integrating H′=−2ρ g with G maximal throughout the interior support, then Cauchy–Schwarz. If max G=0 all variation is at the unique maximum of U, giving zero phase shift, contrary to d>0. Therefore all interior variation occurs strictly past the ground maximum, uniformly away from it by the displayed bounds. Neither endpoint is a maximum of G since G(0)=0 and g at the midpoint is strictly negative. Thus full contrast is used and the initial constant part extends past optical coordinate a. This proves the structural input for the finite problem, including continuous profiles.

## Certificates

Use the two transfer measures and the quadratic estimate (1)–(3) in the accompanying upper bound proof. They require the structural input just proved. Apply that same verification with the following changes.

1. The file control_1.txt labels an auxiliary test, not an extra rank. It excludes .0682≤d≤.07532 using just the six mixed inequalities at v. The extended eighth sine multiplier is identically zero. The enclosing transfer interval is [.0682,.0682+3.006]. The phase distance of the trial frequency from each rank target is bounded by T+25v(.07532−d_v) on the upper-d side. On the lower-d side a nonnegative slack is automatically at most T. The formula for the absolute sine bound uses d_v−.0682. Thus d>d_v. The earlier cubic gap proof (control lambda59.txt, verify_gap.py) now applies without alteration. It uses only the same six ranks, d≥d_v and the structural input. Hence d>.078315.
2. The quadratic upper bound proof at u applies to the finite minimum too. It uses only these six inequalities with d≥.078315. Maximize the finite objective at the right endpoint, apply step 1 there, and use the upper certificate. By nesting this bounds the optimum on the whole interval.
3. For any outside rank m from 3 to 57 assume f_m≤u. The phase bound gives d≤d_u+T/(mu). Take the smaller of .089615 and d_u+.089615/(mu)+10^−9 for the upper d endpoint. Add an eighth sine −sin(mu(x−d_u)) to both transfer vectors a(x),f(x). The sign is negative because the trial terminal angle is now at least the target. Its overshoot is at most T since d>d_u. For the other ranks the phase test remains unchanged. Derivative bounds use the extra positive frequency mu, with the absolute sine bound mu(hi−d_u). The extended nonnegative multiplier rows have ten entries, including the affine and quadratic correction controls. Each control_m.txt proves strict negativity on the full box and contradicts the assumption. For m≥59 the phase bound directly gives f_m≥(a−T/59)/(π−.078315)>u.

Use the cap T = .08961456 for the coefficient tables and include the derivative allowance in Window.md for the complete interval. The remaining verification is exactly the chamber interpolation of the quadratic upper certificate. With ten columns the rounding allowance is 1700/10^10, since 10(20·8+2)<1700. Integer summation has 128-bit headroom. Run sh run.sh with python-flint 0.9.0, NumPy and g++ on Linux. The decimal controls suffice for verification.

Since every finite maximizer attains its finite minimum on the full spectrum as well, the two optimal values coincide. The full objective is pointwise bounded above by the finite minimum, so its maximizers are exactly the same profiles.
