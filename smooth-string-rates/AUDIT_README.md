# Reproduction and review

## Check the statements first

Inspect the printed definitions in logs/lean.txt and read Families4.lean with Result4.lean. Confirm the following points independently.

1. The physical Dirichlet condition is existential in a nonzero solution. The angle is not part of its definition. T(0) = 0 is an index convention.
2. The quantifier over observation ranks is inside the choice of the density. The set entering the supremum contains rank 1 and is bounded above. U is given in blocks of length 2(a+1).
3. The family results take only the rank parameters and, for odd m, a ≥ 1. The parameter subtype supplies 0 < s and s² ≤ 1/128. There is no hypothesis postulating closeness to the limiting list.
4. The claims concern the constructed family, including all positive ranks. They make no assertion about the best possible exponent at fixed contrast or the priority of the result.

## Rebuild and replay

Run the commands in README.md. The original run used the preconfigured mathlib path. The shell script builds 24 mathematical modules and Audit4.lean with warnings as errors. Compare the output against logs/lean.txt. The 22 audited results depend on propext, Classical.choice and Quot.sound. Recheck.lean imports the external dependencies in a fresh environment and submits the project declarations to Lean.Environment.replay. This uses the Lean kernel again. The 24 excluded names in the recorded run are compiler-generated runtime auxiliaries. Recheck.lean also rejects project axioms and verifies that the designated conclusions were absent from the base environment. A zero in place of 15 in the even upper bound should cause type checking to fail with the original proof.

## Check by whole-string propagation

The numerical verifier uses two bounding piecewise constant strings and the state (u′,tu), with no half-string jump recursion. The nominal layers before unit normalization have lengths (π/2) times the stored lengths. At each transition the lower density takes the new level early. The upper density takes the old level throughout and adds the quadratic tilt budget everywhere. Pointwise comparison bounds the eigenfrequencies by the min–max principle. The code records 30 parameter combinations, 525 bracket pairs and 30 normalized lower-bound checks. It also tests failure on deleting the short layer for m = 2. Finite examples have no role in the Lean premises.

## Independent review prompt

Starting with the DD definition and the density construction, try to find a missing mode, a jump with reversed scaling, a rank that is outside both the local and tail estimates, or an incorrect sign when passing the lower bound through normalization. Rebuild without project binaries. Check hashes, inspect the axiom list, then compare the independent enclosure output. Record a failing case verbatim. Use PASS only for a complete reproduction, HOLD for missing dependencies or an unresolved mismatch, and FAIL for a verified counterexample, failed proof or changed artifact under the same manifest.
