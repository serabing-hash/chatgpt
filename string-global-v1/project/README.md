# Global uniqueness and a uniform comparison for five-layer vibrating strings

**Jongmin Choi · Reproducibility supplement v1.0.0 · 27 December 2026**

[Download the full archive](https://github.com/serabing-hash/chatgpt/raw/refs/heads/main/string-global-v1/FiveLayerStrings-Reproducibility-v1.0.0.zip) · [SHA256SUMS](https://github.com/serabing-hash/chatgpt/blob/main/string-global-v1/SHA256SUMS) · [License](LICENSE.md)

## Scope

The objective is the infimum of the odd frequencies divided by their rank and by the second frequency. The admissible densities are symmetric about the midpoint, nonincreasing from a fixed end towards the midpoint, and bounded between 1 and R. Equality of densities is understood almost everywhere. Each layer count refers to one half.

The preprint proves uniqueness among all such profiles for 1 < R ≤ 1.001 and at the exact event R₃ ≈ 1.43112121752517449668. An earlier local opening result then gives a global change of structure in a neighborhood of R₃. A separate uniform comparison bounds the absolute score advantage of any competitor over the continued reference by 0.000008972 for 1 < R ≤ R₃. **Whether R₃ is the first global transition is open.** An earlier strict improvement would require two distinct contrasts with global ties against the reference. The estimates allow equality and small improvements in the interior.

## Reproduction

Download the ZIP and SHA256SUMS to the same folder. On Linux with GNU coreutils, unzip and the dependencies below, run the following commands in a clean directory.

~~~sh
sha256sum -c SHA256SUMS
unzip FiveLayerStrings-Reproducibility-v1.0.0.zip -d proof
cd proof
python -B verify_all.py
~~~

This checks the internal manifest, runs the new verifiers, extracts the endpoint supplement into a temporary directory, and runs its full recursive replay. Use an ordinary Python interpreter with assertions enabled. The tested environment used Linux x86-64, Python 3.12.16, python-flint 0.9.0, NumPy 2.3.5, SymPy 1.14.0, mpmath 1.3.0, SciPy 1.17.0, a POSIX shell and g++ 14.2.0 with C++17, signed 128-bit arithmetic and the undefined-behavior sanitizer. A writable temporary directory with permission to run compiled code is required. The checks work offline after dependencies are installed. Keep new logs outside the extracted tree.

For a quick integrity and archived-log check use `python -B verify_all.py --logs`. This option skips recomputation. To recompute only the new checks use `python -B verify_all.py --current`. If a command fails, inspect the first error. An interrupted process or a missing dependency gives no mathematical verdict. Order of parallel output and last digits of enclosures can vary.

## Reading the files

| Path | Role |
|---|---|
| tubes/ | Three connected regimes with 200 certified segments, 4,351 inactive-rank checks, 9,541 contact cells and the derivative estimates. The event and branch data are inputs to independent enclosure tests. |
| low27/dual.py | Regularized physical design and contact bounds on 160 closed parameter intervals and 81,270 spatial intervals. Includes the design checks. |
| low27/simplex_interval.py | Probability-coordinate comparison, including the squared factor in the forcing. The final contraction factor is less than 0.841087. |
| link.py | Checks the zero-contrast identification of the two regularized designs. |
| envelope/bound.py and triple.cpp | Cubic transfer inequalities for 30 closed parameter intervals. The multipliers in controls.json are fixed witnesses. All 271,573,394 spatial cube visits are accounted for in run.log. |
| envelope/gap.py | Combines the preceding inequalities with the monotone normalized reference loss. Its numerical result relies on the separate proofs in tubes and bound.py. |
| Ising104_20261227_R3_Uniqueness.zip | Endpoint proof, detailed sign and jump reductions, alternate checks, earlier supplements and the base local theorem. Start with AUDIT_README.md and Proof_R3.md inside this archive. |
| endpoint.log | Output of a fresh full recursive replay of that supplement. Other logs accompany the corresponding scripts. |

The embedded archives preserve earlier proof stages and their original historical review labels and manifests. Their statements of what was open apply at the time of each stage. Use the present preprint for the scope of the result. Predictor generation, development scripts and numerical optimization are unnecessary for verification. Do not run development scripts against the only copy of the data.

No external peer review or priority determination is implied. Please cite the author, title, version and the exact repository revision used. Original work is licensed under [CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/).
