# Internal three-stage review

The paper establishes two statements about a symmetric Dirichlet string. The first quantifies over every global maximizer for 0 < R − R₃ ≤ 10⁻²⁹⁹. The second compares explicit profiles to the supremum over the full six-layer class at one exact rational R. These statements use different stationary conditions. All computations in this review were performed before release. The detailed derivations are in the paper, the three audit notes and the mathematical supplements. Temporary paths in logs have been shortened.

| Stage | Tests and proof obligations | Evidence under verification/ | Result |
| --- | --- | --- | --- |
| 1. Antecedents | Identify the event by its equations and root cube. Repeat the original nested drivers, the endpoint result for the six-test objective, the four ordered comparisons and the directed checks. Repeat the five-layer cover and reverse shooting. | fa/audit.md, fa/replay_base.log, fa/link_check.log, fa/local_check.log, logs/prior.log, logs/core.log, logs/alternate.log, logs/directed.log | PASS |
| 2. All optimizers | Control the tilted maximizer and the quantitative cubic bound, check localization before differentiating, recover a common positive multiplier, exclude missing sites and prove the no-gap implication. | la/audit.md, la/cross.log, new/penalty/Proof.md, new/dist/Distance.md, logs/new.log, logs/block.log, fa/audit.md | PASS |
| 3. Entire restricted class | Show that a maximizer must split. Isolate that branch uniformly and at the rational contrast. Bound the seven-layer score, then control the two continuous regularizations by the half-string norm. Compare integers and recompile the Lean lemmas. | wa/audit.md, wa/check.log, new/six/Split.md, new/six/witness.json, logs/safeguards.log, wa/controls.log, logs/lean.log | PASS |

## Why the comparison is global

The reference objective in Stage 1 has six tests. The comparison at the event bounds this objective even for arbitrary monotone competitors. The reference remains feasible on the right. The tilted comparison then localizes everyone capable of matching it. This justifies the multiplier and contact arguments for an actual maximizer before an interval root is invoked. For the restricted class, compactness plus stationarity and root uniqueness bound the true maximum. Assuming the numerically observed split shape in advance would create a gap.

## Decision rule

PASS requires the analytic implications and the specified inclusions with strict margins, matching source data, successful compilation and rejection of the corrupted cases. HOLD applies if any dependency is absent, a bound is inconclusive, or a required run is incomplete. FAIL applies to an invalid implication, a verified counterexample, a false bracket or acceptance of a corrupted input that the stated test should reject. Six earlier and twelve current deliberately damaged cases were rejected. These are controls of the implementation. They cannot establish a general theorem on their own.

The older log announcing an open unrestricted case predates the subsequent FT comparison. The separate prior test at 1.43112122 concerns another contrast. It is not evidence for the size of the right interval. No claim of independent peer review, complete formalization, maximal range or unrestricted uniqueness is made. Alternative calculations share Arb, input data and portions of the prior comparison machinery. The Lean file checks conditional implications and exact arithmetic. In particular its premises about the spectrum and the full-class brackets must be discharged by the paper and the numerical certificates.

## Instructions for a fresh audit

Start with the string equation and layer convention. Without reading the reported answers, reconstruct the event in physical coordinates, bound the omitted ranks and verify the endpoint result for the six-test objective. Check the window argument on the tilted maximum and both signs of the corrected weights in the large-distance estimate. Verify that all relevant variations share one multiplier. Try to construct a disconnected exceptional cluster or a restricted maximum outside the split cube. Finally reconstruct the split equations with the probability constraints eliminated. Evaluate the integer witness with independent phase indexing, check the error from both smoothings and compare against the upper endpoint for the six-layer class. Report the first failed or inconclusive step with the exact inputs and an interval or proof. Keep a numerical replay separate from a review of the mathematical implications.
