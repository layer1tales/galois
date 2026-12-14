# Paper IV — Polynomial Quadratic Signatures with an Abelian Normal Subgroup (14 December 2026)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25213142.svg)](https://doi.org/10.5281/zenodo.25213142)

*Hereditary marked reconstruction, an unbounded-class family, and the obstruction to local Frobenius gluing*  
François Soto · Google Gemini  
**Zenodo Preprint (v1.0):** [`10.5281/zenodo.25213142`](https://doi.org/10.5281/zenodo.25213142) · **All versions:** [`10.5281/zenodo.25213141`](https://doi.org/10.5281/zenodo.25213141)

## Overview

This directory contains the 14 December 2026 manuscript for Paper IV (`Paper4_Final.tex` / `Paper4_Final.pdf`) together with its checked partial Lean 4 companion (`lean/`).

Working in a marked-overgroup model — a monic squarefree $f \in \mathbb{Z}[X]$ of degree $n \ge 2$ and coefficient bit bound $h$, certified root labels $\alpha_1, \ldots, \alpha_n$, a permutation $2$-group $P \le S_n$ containing $G = \operatorname{Gal}(f)$, and a supplied normal abelian subgroup $U \triangleleft P$ of index $q = [P : U]$ — the manuscript establishes:

1. **Uniform quadratic signatures and hereditary marked reconstruction (`Theorem 2.1`, `Lemmas 3.1 & 4.1`, `Proposition 5.1`):** Fourier coordinates on the $U$-orbits convert the $P$-action into monomial substitutions with diagonal abelian kernel $D = P \cap T \supseteq U$ of index $[P : D] \le q$ (`Lemma 3.1`). Distinct-exponent transfer prevents cancellation across at most $q$ coset terms (`Lemma 4.1`), and formal cyclotomic coefficient extraction yields deterministic integer arithmetic circuits of degree at most $\Delta = E n(n+1)/2 \le n^2(n+1)/2$, size polynomial in $n$, $q$, and the generator input, and $\log_2 \|F_a\|_1 \le \log_2 q + \Delta \log_2 n$. Common Tschirnhaus substitution and certified integer recovery produce exact nonzero quadratic signatures in expected bit complexity polynomial in $n, h, q$ and the generator input, and factoring-free gcd-free square-class relation kernels (`Proposition 5.1`) reconstruct the actual marked group $G$ after at most $n - 1$ strict subgroup cuts without integer factorization or analytic hypotheses.
2. **Automatic normal abelianizing base field (`Theorem 6.1`):** From the same marked-overgroup input, constructs an explicit defining polynomial and marked embedding for the normal subfield $K = L^{G \cap D}$ of degree at most $q$ with abelian relative Galois group $\operatorname{Gal}(L/K)$ in expected $\operatorname{poly}(n, h, q)$ time.
3. **Sharper hereditary circuits of unbounded nilpotency class (`Proposition 7.1`, `Theorem 7.2`, `Section 7.2`):** For the parity-shear family $P_m$ ($m = 2^k \ge 2$) of degree $4m$, order $2^{2m} m$, and nilpotency class exactly $m$ (`Proposition 7.1`), constructs at most $2m$ integer relative invariants (not all zero) of degree at most $5m - 2$ in a shared circuit of $O(m^2)$ gates for every subgroup $H \le P_m$ and sign character $\chi$ (`Theorem 7.2`), together with an explicit degree-$2m$ normal-base resolvent (`Section 7.2`).
4. **GRH-conditional Frobenius generation, local-gluing obstruction, and scope boundaries (`Theorems 8.1 & 9.1`, `Section 10`):** Under Dirichlet GRH, actual global Frobenius representatives for primes $p \le B_0 = 3\operatorname{bit}(D_0)^2$ ($D_0 = 8|\operatorname{disc}(f)|$, $p \nmid D_0$) generate any $2$-group $G$ (`Theorem 8.1`). A degree-12 arithmetic counterexample ($E_1, E_2, E_3$ dihedral of degree $8$, $[L:\mathbb{Q}] = 64$, `Theorem 9.1`) proves that global automorphism membership, intersection agreement, and conjugacy agreement on every proper-subfamily compositum $E_S$ still fail to certify global Frobenius-class membership. `Section 10` explicitly delimits scope: the small-index hypothesis fails on $D_8^r$ (abelian index $\ge 2^r$), prescribed orbit-sum evaluators meet a binary-code weight-enumerator counting obstruction, and universal polynomial-time reconstruction for arbitrary finite $2$-groups is not claimed.

## Directory Contents

- `main.tex`: Self-contained LaTeX source (14 December 2026, SHA-256 `ba29e5f297c3b47c99a2642735f18765fdd6e3c41d28a12355f8210bb570443f`; differs from the pre-attribution `manuscript_sha256` `d1ca175b1267bb4122e5efa378568a9e571b3ee99f7fa29e32aefacc3ddb638b` recorded in `lean/SOURCE_MANIFEST.json` and `lean/MANUSCRIPT_REFERENCE.md` solely by adding `Google Gemini` to `\author` and `pdfauthor`, with zero mathematical changes).
- `main.pdf`: Compiled 13-page PDF of the manuscript (SHA-256 `5c6e02d9c0bf12d4e21bce1dc4f81962179d5a194087a98217cdba2bdab627bd`).
- `references.bib`: BibTeX mirror of the 7 inline `\bibitem` entries in `main.tex`.
- `lean/`: Partial Lean 4.19.0 formalization companion (pinned Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`), comprising 4 mathematical modules (`Paper4/MonomialSeparation.lean`, `Paper4/CharacterTransfer.lean`, `Paper4/HereditaryRefinement.lean`, `Paper4/QuadraticSignatures.lean`; `54` explicit theorem declarations; `65` audited theorem declarations including generated helpers; `73` audited safe declarations), combined standalone source (`Paper4_Lean_Companion.lean`), automated axiom audit (`AxiomAudit.lean`), formalization map (`FORMALIZATION_MAP.md`), manuscript reference (`MANUSCRIPT_REFERENCE.md`), verification report (`Paper4_Lean_Verification.md`), verifier & bundle scripts (`verify.py`, `prepare_bundle.py`, `test_verifier_lifecycle.py`), recorded verification logs (`verification/`), `SOURCE_MANIFEST.json`, and `PACKAGE_SHA256SUMS.txt`.

> **Formalization scope note:** `main.tex` itself claims no machine-checked proof of the manuscript. As documented in `lean/README.md`, `lean/FORMALIZATION_MAP.md`, and `lean/Paper4_Lean_Verification.md`, `lean/` is a separate supporting-theorem companion verifying 54 algebraic and finite-group theorems (noncancellation of separated-exponent transfers under actual scaled variable substitutions, quotient-transfer covariance and Vandermonde power-transfer nonvanishing, hereditary finite-$2$-group character separation/stopping and strict-cut bounds, and the complete finite-support square-class relation equivalence over finite Galois extensions) using only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The complete reconstruction algorithm, Fourier/character construction, exact integer recovery, bit-complexity analysis, automatic base theorem, explicit parity-shear family theorem, analytic prime bound, and degree-12 arithmetic counterexample remain outside the Lean formalization.

## Building the Manuscript

`main.tex` is completely self-contained (inline bibliography, no external `.sty`/`.bib` dependencies). Compile with Tectonic or two passes of `pdflatex`:

```bash
tectonic main.tex
```

or

```bash
pdflatex main.tex && pdflatex main.tex
```

## Reproducing the Lean 4 Companion

With `elan`, Git, and Python 3 installed, run from `lean/`:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 verify.py
```

See `lean/README.md` and `lean/Paper4_Lean_Verification.md` for full reproduction details and checksum verification (`sha256sum -c PACKAGE_SHA256SUMS.txt`).
