# Sharp frequency ratios for single-well strings and uniform approximation of the extremal spectrum

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID 0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X)

Reproducibility files for the preprint dated 24 December 2026. The paper contains the analytic proofs. This folder is self-contained for the checks below. It has no input data downloads, package dependencies, seeds or network calls.

[Repository folder](https://github.com/serabing-hash/chatgpt/tree/main/single-well-strings)

## Run the checks

Use Python 3.10 or later. The reference run used CPython 3.12. Run from the directory containing this README. The first two commands work on any platform with Python. Substitute python3 if needed.

~~~sh
python -B verify.py
python -B layers.py
~~~

For an automated comparison on Linux or another system with GNU coreutils, use a fresh copy of the folder and run

~~~sh
set -eu
sha256sum -c MANIFEST.sha256
python -B verify.py > actual.txt
diff -u expected.txt actual.txt
python -B layers.py > observed.txt
diff -u illustration.txt observed.txt
~~~

The manifest covers the five files other than the manifest itself, using LF line endings. On macOS use shasum -a 256 -c MANIFEST.sha256. On a platform with a different math library, inspect any rounding differences in the final file separately. Running the scripts needs no TeX installation.

## What each test establishes

| Paper location | Check | Scope |
| --- | --- | --- |
| Sections 1, 3 and 5 | Sort the limiting mixed and fixed-end block lists, compare with the envelope and invert the nodal counts | All 1 to 100 ranks for each denominator 1 to 100 in each of A, B and C |
| Section 6 | Test the low and high estimates at the split using an integer upper bound for K | Three positive rational s per denominator and class |
| Section 7 | Compare the two-step product bound by integer cross multiplication | All 161,700 ordered triples m < h < n up to 100 in each class |
| Section 9.1 | Derive the two Fourier products, complementary norms, spectral gaps and Schur bounds | Exact fractions at m = 3, n = 5 and e = 1/1000 |
| Sections 5, 9.2 and 10.1 | Propagate the lifted angle and bisect its exit levels | Floating-point examples and an independent two-layer formula |

In A the density is nonincreasing and the right end is free. In B both ends are fixed and the density is a single well. C adds reflection symmetry to B. The tables printed by layers.py are frequency ratios. Square a ratio to obtain an eigenvalue ratio.

For class C with m = 3 the limiting list begins 1, 1, 1, 2, 3, 3, 3, 4, 5. In each block of four, three entries are odd and the last is even. At m = 4 the corresponding list begins 1, 1, 1, 1, 3, 3, 3, 3, 5.

## Reading the verification output

The exact test must exit with status zero and reproduce expected.txt. A missing file, exception, nonzero status or exact mismatch leaves the reproduction unverified. The smooth example gives a certified lower bound of 26438789993/9515579862 for the eigenvalue ratio. Its excess over 25/9 is 19871129/28546739586. The analytic complement estimate in Section 9.1 is needed to justify these fractions. No matrix truncation is used.

The examples in layers.py take q = s^6 and the optical lengths in Table 1. They illustrate finite contrast, including s outside the small-parameter range of the uniform bound. Bisection uses the lifted angle of the vector formed by the derivative and the frequency-scaled displacement. Floating-point output cannot resolve arbitrarily tight clusters. The script checks the third and fifth frequencies of the symmetric two-layer half against the explicit formula in Section 10.1. Its diagnostics have no role in certifying an infinite limit.

## Independent review

1. Check the sign in the phase comparison with a decreasing square root of density. At a join the variational test imposes continuity of values.
2. Count the central interval separately for odd denominators. Test both multiples of the even period and their neighbors.
3. Recompute the last-mean projection in Section 4. Dropping this projection changes the fixed-end limit.
4. Check the movement of jumps in the smooth majorant and the separate estimates on either side of rank 1/s.
5. Check the common small-amplitude neighborhood in Section 8 using the transformed potential. A separate derivative at each rank would only establish a pointwise conclusion.
6. Check the order of B3 and B5 in the rational bound. The full complement inverse is estimated in operator norm.

A successful execution confirms the specified checks. It does not establish priority, peer review, or all-index validity by computation.

## Build the manuscript

The standalone source SharpStringRatios.tex is distributed with the PDF. In the directory containing the source, run the following commands with a standard TeX Live installation including Latin Modern and the AMS packages. Bibliographic entries are embedded.

~~~sh
pdflatex -halt-on-error -interaction=nonstopmode SharpStringRatios.tex
pdflatex -halt-on-error -interaction=nonstopmode SharpStringRatios.tex
pdflatex -halt-on-error -interaction=nonstopmode SharpStringRatios.tex
~~~

The reference source has SHA-256 ecfc91b2569d18fd34843134b69822457041716bf2cc5b5aaa295e2b37eedee3. The reference PDF has 17 pages. TeX distributions may vary in font embedding and PDF metadata. Check the log for missing references and overfull lines.
