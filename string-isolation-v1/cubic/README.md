# Cubic isolation certificate

This directory is sufficient to regenerate and verify the numerical inputs of the local cubic isolation theorem. It does not depend on an external proof archive, an optimization program or network access.

## Replay

Use Linux, Python 3.12, python-flint 0.9.0 and NumPy 2.3.5, with Python assertions enabled. After installing the two dependencies in requirements.txt, run the following command here.

    python -B run.py

Use a writable temporary directory. The entry point works in a temporary copy of the reference solvers. The branch predictor file is generated afresh from the included decimal seeds. Only successful completion of all checks counts as a numerical verification.

## What is checked

- tubes/build.py generates degree-twelve polynomial predictors. No prior accuracy is assumed.
- tubes/verify.py applies a uniform Newton contraction on the reference system, joins neighboring boxes and checks mode labels, omitted ranks and the contact primitive. It also checks earlier continuation pieces. Only the final segment from block 28 through 63 is needed for this theorem.
- reverse_check.py uses shooting from the midpoint in a second coordinate system to enclose the final contact event.
- local/ref.py converts the validated reference to ground-angle coordinates.
- local/rank.py checks that five independent changes preserve solvability of the order-two correction in the sharpness proof.
- local/scalars.py tests the rational constants used to absorb the error terms.
- local/extcost.py verifies the first-moment charge on exterior plateaus.
- local/nonlinear.py encloses the signed anchor term directly and uses a seven-dimensional backward completion of squares for the full inner quadratic form. The cells do not restrict admissible comparison densities to a mesh.

The expected final results are 72 exterior boxes, 72 inner boxes and minimum integer pivot floor 19138 for the recorded environment. The script checks positivity of each pivot directly. A pivot size is specific to its coordinates and mesh. The analytic proof in the companion manuscript explains how the finite interval checks imply estimates for arbitrary monotone profiles.

## Scope

The conclusion is a sharp local comparison for H at most 10⁻⁷ and contrasts between the specified rational lower endpoint and the exact third event. These checks give no global optimality statement for distant comparisons and do not establish that this is the first global transition.

## Provenance

The reference continuation, event tests and transfer routines derive from Jongmin Choi's five-layer string calculations and retain the included CC BY-NC 4.0 terms. This distribution generates the predictors offline and adds the local comparison tests. It verifies the signed anchor term in the proof directly, preserving the cancellation among the six ranks. The Python interpreter and imported libraries keep their own licenses.
