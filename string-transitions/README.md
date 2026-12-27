# Structural Transitions and Global Optimality Criteria for Vibrating Strings with Symmetric Single-Well Densities

Jongmin Choi · Independent Researcher, Seoul, Korea · [ORCID 0009-0008-7448-514X](https://orcid.org/0009-0008-7448-514X)

Preprint v1.0.0 · 27 December 2026 · [CC BY-NC 4.0](LICENSE.md) · No peer review is claimed.

[TeX source](StringTransitions.tex) · [Proof guide](GUIDE.md) · [Checksums](SHA256SUMS) · [Reference run](REPLAY.txt)

For a symmetric string fixed at both ends with density decreasing weakly toward its midpoint, we maximize the worst normalized odd frequency relative to mode two. At the third local event one of four sharp interfaces opens into an interval of smooth variation. In an explicit narrow range just to its right, a sixth constant layer per half strictly improves on every five-layer half. Six spectral tests suffice throughout a specified contrast window.

**Open question.** The unrestricted optimum at the exact event and the first global transition are unresolved. The finite tests in Section 13 are criteria on continuous domains. A successful replay does not decide them.

## Obtain and check the files

Run the following on Linux. If starting from the extracted companion archive, begin inside the directory containing replay.py, skipping the Git commands.

~~~sh
git clone --depth 1 --filter=blob:none --sparse https://github.com/serabing-hash/chatgpt.git string-study
cd string-study
git sparse-checkout set string-transitions
cd string-transitions
sha256sum -c SHA256SUMS
python3.12 -m venv ../string-venv
. ../string-venv/bin/activate
python -m pip install -r requirements.txt
python -B replay.py
~~~

The reference run used CPython 3.12.16, python-flint 0.9.0, NumPy 2.3.5, SciPy 1.17.0, mpmath 1.3.0, SymPy 1.14.0 and GNU g++ 14.2.0 on x86-64 Linux. Install a C++17 compiler with signed 128-bit integers, sh and standard build tools. The temporary directory must allow execution. A full run can take several minutes. The verifier itself requires no network. Run without Python optimization and without compiler flags that disable assertions, contract arithmetic or enable fast-math.

For a subset use `python -B replay.py --quick`. It skips the large cover and transfer computations. Only the full command should end in **PASS complete replay**. A traceback, failed assertion, missing dependency or interrupted run leaves that check incomplete. Output ordering may vary with scheduling. The cover generator proposes branch decisions, and a separate checker must accept the generated tree. The reference tree has 570,958 nodes. The complete generator and verifier replace a stored copy of the tree.

## Build the paper

Use a full TeX Live installation. The source includes its bibliography and diagram. No bibliography processor, shell escape, external figures or data files are required.

~~~sh
for i in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode StringTransitions.tex || exit 1
done
~~~

The reference build produced 30 A4 pages. PDF metadata and binary hashes can vary with the TeX installation. Cite the preprint title, author, version and the exact Git commit used for reproduction. See [GUIDE.md](GUIDE.md) for the separation between the proofs, numerical proposals and interval checks.
