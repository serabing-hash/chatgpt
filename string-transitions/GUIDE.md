# Reading the proof and replaying the certificates

Each directory is a separate calculation. Symbols are defined locally. In particular the optical deficit called d in the transfer notes is Δ in Section 10. The d in the separation test is the deviation in Section 12. Counts in the main paper are per half. Four interior jumps give five constant layers. All inputs are included.

## Sections 1–9. The three local events

Start with the analytic arguments in the paper. In local/, events.py certifies the event roots and differentiated systems, contacts.py checks strict contact signs and the remaining ranks, and reverse.py checks the reversed coordinates. The three rows of seeds.txt are proposals. The optional precise.py computes high precision approximations and plays no role in the proof. The event scripts used with the optical and phase calculations share the same seeds. The local and certificate directories are separate entry points.

## Section 10. The six tests

Read [Window.md](Window.md) and [ranks/Proof.md](ranks/Proof.md) before [Pointwise.md](Pointwise.md). The first part works at a maximizer of the six tests. The second extends the result above a threshold by relocation. This order avoids assuming the complete infinite comparison on a reduced optimizer.

- bridge.py checks a feasible design. The auxiliary rank 1 control is a label with zero added multiplier. The payoff inequalities use only six ranks.
- [transfer](transfer/Proof.md), [gap](gap/Gap.md) and [upper](upper/Proof.md) develop the transfer bounds. The finite-maximizer structure is proved in Section 10. The transfer estimates apply when that structure and the stated test inequalities hold. The transfer/ check is a weaker bound included to explain the argument.
- dmin and dmax narrow the allowed deficit. [cap](cap/Proof.md) gives a sharper cap and one witness for each omitted essential frequency.
- [certificate](certificate/Proof.md) and [relocation](certificate/Relocation.md) control redistributions. The relevant six simultaneous gains are obtained from the individual rows. The corollaries about the exact event can be read after the reduction.
- beyond and windows handle the reversed tests and the open mass windows in Pointwise.md. The [central exclusion](certificate/Central.md) is auxiliary. Run the full replay to check the cross-directory constants.

## Sections 11–14. From the restricted optimum to a separated problem

- [four/Theorem.md](four/Theorem.md) derives the seven-variable bounds. The C++ generator and checker are compiled and run separately by replay.py. The explicit example uses all the digits of four/six.txt.
- [active/Proof.md](active/Proof.md) gives the multiplier estimates. [support/Proof.md](support/Proof.md) proves isolation of the first rise and bounds the varying length.
- [phase/Proof.md](phase/Proof.md) establishes the quadratic inequality. [phase/Nonlinear.md](phase/Nonlinear.md) supplies the full angle calculation, clamping argument and error estimates. The phase scripts enclose coefficients on intervals rather than sampling admissible densities.
- [Compression.md](Compression.md) proves the positive quadrature estimates. [Separated.md](Separated.md) treats the constant cutoff first and then the tighter cutoff. The paper presents the tighter version first. The explicit obstruction for N from 50 to 113 concerns only the constant cutoff.

The final two tests require either a certified upper bound over a separated parameter domain or a witness of strict improvement. No successful test of either kind at the exact event is included.
