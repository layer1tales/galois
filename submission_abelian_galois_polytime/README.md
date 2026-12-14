# Paper II — Direct Reconstruction and Local Arithmetic of Abelian Galois Groups (Revised 14 December 2026)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25212047.svg)](https://doi.org/10.5281/zenodo.25212047)

François Soto · Google Gemini  
**Zenodo Preprint (v1.0):** [`10.5281/zenodo.25212047`](https://doi.org/10.5281/zenodo.25212047) · **All versions:** [`10.5281/zenodo.25212046`](https://doi.org/10.5281/zenodo.25212046)

## Overview

This directory contains the revised 14 December 2026 manuscript for Paper II together with its scoped partial Lean 4 formalization companion.

For a squarefree polynomial $f \in \mathbb{Z}[X]$ of degree $n$ and height $H$ with abelian splitting field $L/\mathbb{Q}$, the paper proves deterministic algorithms whose bit complexities are polynomial in the dense input even when $[L:\mathbb{Q}]$ is exponential in $n$:

1. **Direct abelian recognition and reconstruction (`Theorem 1`):** Decides whether $G = \operatorname{Gal}(L/\mathbb{Q})$ is abelian and, on acceptance, returns certified complex root enclosures and a minimum-cardinality independent generating set of size $d(G) \le \lfloor n/2 \rfloor$ (sharp for every $n$) in $\operatorname{poly}(n, \log(2H))$ bit operations, using Lagrange resolvent valuations, coprime ideal refinement with Smith normal form scaling, and cyclotomic completion via one Linnik auxiliary prime (plus complex conjugation at $\ell = 2$) — without an integer-factorization oracle or analytic hypothesis.
2. **Local actions at every supplied prime (`Theorem 2`):** For any supplied rational prime $p$, computes independent bases for the decomposition group $D_p$ and full inertia group $I_p$, their invariant factors and binary orders ($e_p$, $f_p$), and a representative of arithmetic Frobenius in $D_p/I_p$ on the original labelled roots in $\operatorname{poly}(n, \log(2H), \log p)$ bit operations, combining action kernels on unfactored reduced residue algebras of $p$-maximal orders with faithful projections of bounded primary rank. Every constructed auxiliary field is a compositum of at most four input factor fields (degree at most $n^4$; $n^2$ at odd $p$ and $n^3$ at $p=2$ for inertia alone), with no polynomial factorization over $\mathbb{F}_p$ at the supplied prime.
3. **Structural, relation, and conductor outputs (`Theorem 3`):** In the same polynomial-time bounds, returns invariant factors, independent basis, exact binary order $|G|$, membership and unique discrete-logarithm coordinates, Frobenius lookups, field-intersection degrees $[L_1 \cap L_2 : \mathbb{Q}]$, relative kernels $\operatorname{Gal}(L_1 L_2 / L_2)$ (including explicit abelian base fields $K_0/\mathbb{Q}$), and the supplied-prime conductor exponent $v_p(\mathfrak{f}(L))$ via fixed-field integral orders and $p$-maximal discriminant valuations.
4. **ERH comparison (`Propositions 6 & 13`):** Proves a shorter deterministic reconstruction baseline and optional completion bound under Dirichlet GRH so the direct mechanism is evaluated separately from conditional polynomial-time existence.

## Directory Contents

- `main.tex`: Self-contained revised LaTeX source (14 December 2026, SHA-256 `8447a8ea6475a2aed669492a33f9ece58f2e0921fa2375f43387ea77a3dc2b78`; differs from the pre-attribution `manuscript_sha256` `4f4feeee74ba01a18d79b6571f7d97d02f409f989c60b6a3839427b583a472c2` recorded in `lean/SOURCE_MANIFEST.json` solely by adding `Google Gemini` to the title block and PDF author metadata, with zero mathematical changes).
- `main.pdf`: Compiled 22-page PDF of the revised manuscript.
- `references.bib`: BibTeX mirror of the 15 inline `\bibitem` entries in `main.tex`.
- `lean/`: Scoped partial Lean 4.19.0 formalization companion (pinned Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`), comprising 12 mathematical modules (`140` explicit theorem declarations; `250` audited modular theorem declarations including generated helpers), combined standalone source (`Paper2_Lean_Companion.lean`), automated axiom audit (`AxiomAudit.lean`), formalization map & scope review (`FORMALIZATION_MAP.md`, `Scope_Review.md`), verification report (`Paper2_Lean_Verification.md`), verifier lifecycle regression (`test_verifier_lifecycle.py`), recorded verification logs (`verification/`), `SOURCE_MANIFEST.json`, and `SHA256SUMS`.

> **Formalization scope note:** As documented in `lean/README.md`, `lean/FORMALIZATION_MAP.md`, and `lean/Scope_Review.md`, `lean/` is a compiled partial formalization of supporting mathematics (group actions, primary generation, resolvent sums and scalar descent, valuation-row spans, lattice presentations, invariant factors, relative kernels, local nilradical/Frobenius algebra, elementary dyadic prime-lifting steps, socle-based faithful projections and unique lifts, and reduced-algebra action kernels). The complete abelian reconstruction theorem, local class field theory and number-field decomposition/inertia/Frobenius identifications, Linnik's theorem, and full bit-complexity bounds are not claimed as Lean theorems.

## Building the Manuscript

`main.tex` is completely self-contained (inline bibliography, no external `.sty`/`.bib` dependencies). Compile with two passes of `pdflatex` or with Tectonic:

```bash
tectonic main.tex
```

or

```bash
pdflatex main.tex && pdflatex main.tex
```

## Reproducing the Lean 4 Companion

With Lean 4.19.0 installed (selected automatically by `lean/lean-toolchain`), run from `lean/`:

```bash
lake exe cache get
python3 verify.py
```

See `lean/README.md` and `lean/Paper2_Lean_Verification.md` for full reproduction details and checksum verification (`sha256sum -c SHA256SUMS`).
