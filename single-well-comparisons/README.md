# Simultaneous eigenvalue comparisons for symmetric single-well strings

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID 0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X)

Preprint v1.0.0 · 26 December 2026 · This manuscript has not undergone peer review.

## Question and results

For a string with fixed ends, set A(j) = λ(j)/j². Call m a record if A(n) > A(m) for every n > m. Theorem 1 constructs one analytic symmetric single-well density for any given finite subset of {2,3,…}, with the opposite strict inequality at every other denominator. Theorem 2 relates the possible record sets to regularity. Section 6 gives a Lipschitz example with exactly the even indices as records.

The [standalone TeX source](SimultaneousComparisons.tex) contains the proofs, references and license. The code here reproduces finite checks. It cannot certify the infinite comparisons on its own.

## Build the manuscript

Use a full TeX Live installation with pdfLaTeX. No bibliography processor, figures or external data files are required. Run from this directory.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error SimultaneousComparisons.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error SimultaneousComparisons.tex
~~~

Rebuilding can change PDF metadata or font embedding. The checksum list covers the distributed source and tests.

## Reproduce the checks offline

Use Python 3.9 or later with the standard library. Do not use the optimization flag that disables assertions. These commands use a POSIX shell with diff and sha256sum.

~~~sh
sha256sum -c SHA256SUMS
python3 -B verify.py > observed.txt
diff -u checks.txt observed.txt
python3 -B digits.py > observed-digits.txt
diff -u digits.txt observed-digits.txt
~~~

On other systems run the two Python programs and compare the console output to the bundled text files. A successful diff prints nothing.

- **Section 5.4.** Two rational expansions give the same second-order coefficients. For D = {2,5} the five scaled floors are 967, 620, 421, 299 and 220. All 16 subsets of {2,3,4,5} are tested at the specified parameters. The paper also gives a table-free bound.
- **Section 6.** Bisection checks the odd Robin branch. Across four parameter choices, 50,880 pairs are checked in floating point. Small platform-dependent numerical differences are possible.
- **Section 4.** The digit program checks rational intervals of possible completions of finite prefixes. It tests the scaling and reflection conventions used in the proof. It does not identify individual records of the infinite construction.

## License

Copyright © 2026 Jongmin Choi. The manuscript, programs and reference output files in this directory are licensed under [Creative Commons Attribution–NonCommercial 4.0 International](https://creativecommons.org/licenses/by-nc/4.0/) (CC BY-NC 4.0). Credit the author, link the license and indicate changes. Commercial use requires separate permission.
