# Paper III — Deterministic Galois Reconstruction for Class-Two Groups and Structured Relative 2-Extensions (14 December 2026)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25212667.svg)](https://doi.org/10.5281/zenodo.25212667)

François Soto · Google Gemini  
**Zenodo Preprint (v1.0):** [`10.5281/zenodo.25212667`](https://doi.org/10.5281/zenodo.25212667) · **All versions:** [`10.5281/zenodo.25212666`](https://doi.org/10.5281/zenodo.25212666)

## Overview

This directory contains the 14 December 2026 publication manuscript for Paper III together with its checked structural and algebraic Lean 4 companion.

The paper establishes deterministic polynomial bit-complexity bounds for labelled Galois reconstruction on certified complex root disks under an absolute class-two promise and two structured relative $2$-group promises over an explicit normal base $E \subset K$ (of degree $D = [E : \mathbb{Q}]$ and input bit length $b_E$), alongside explicit scope delimiters:

1. **Common coherent arithmetic engine (`Proposition 3.1`):** Reconstructs a compatible group from a supplied central quotient using one persistent projector controlling every coordinate of each event (including over a product of base fields), with explicit composite-support and trace-precision bounds.
2. **Absolute class-two reconstruction (`Theorem 4.1`):** For any squarefree $f \in \mathbb{Z}[X]$ whose Galois group $G = \operatorname{Gal}(K/\mathbb{Q}) \le S_n$ is nilpotent of class at most two, computes full labelled reconstruction in $\operatorname{poly}(n, h_f)$ bit operations, computing its first quotient by an abelian measurement (`Corollary 3.8`).
3. **Relative abelian $2$-group reconstruction (`Theorem 6.2`):** Given a supplied explicit normal base $E \subset K$, $G$ a $2$-group, and $\operatorname{Gal}(K/E)$ abelian, computes full labelled reconstruction in $\operatorname{poly}(n, h_f, D, b_E)$ bit operations via height-controlled square-class descent over explicit quadratic towers (`Proposition 5.1`), complete marked Kummer relations, and compatible base lifts.
4. **Central relative commutators (`Theorem 7.1`, `Lemma 7.2`):** Permits a nonabelian relative kernel $R = \operatorname{Gal}(K/E)$ whenever $[G, R] \subseteq Z(G)$, reconstructing the full labelled group in $\operatorname{poly}(n, h_f, D, b_E)$ bit operations via a normal-core bound $[N : \operatorname{core}_G(N)] \le |(G/R)^{\mathrm{ab}}|$ yielding normal local fields of degree at most $D|S^{\mathrm{ab}}|n^2$ ($S = \operatorname{Gal}(E/\mathbb{Q})$). A degree-twelve example (`Example 7.3`) has absolute class three, nonabelian relative kernel, and $[G, R] \not\subseteq R'$.
5. **Scope, applications, and limitations (`Theorems 8.2, 8.3`, `Proposition 9.1`, `Appendix A`):** Establishes polynomial-time constant-norm and parameterized shifted-norm conjugate-pair product-square tests, gives an explicit structural normal class-two base bound, documents an exact obstruction to invariant-extension filtering in Frattini character evaluation (`Proposition A.2`), and provides an explicit splitting-field fallback (`Theorem A.5`). Arbitrary relative class-two reconstruction remains open in this work.

## Directory Contents

- `main.tex`: Self-contained publication LaTeX source (14 December 2026, SHA-256 `49f83955b8c70e5d414e8f177c872a2f365063e09aed48c185354997b35a50b3`; differs from the pre-attribution source `41339ff0da216ec99dbc7005e4962ec05ce40098a0706b9f24df0e24ca86a3a2` solely by adding `Google Gemini` to `\author` and `pdfauthor`, with zero mathematical changes).
- `main.pdf`: Compiled 39-page PDF of the publication manuscript (SHA-256 `668bdd87ebdc46ac7f9c0db39ab2b85e59354d4f8245f6ad6de7b8fd5de82996`).
- `references.bib`: BibTeX mirror of the 22 inline `\bibitem` entries in `main.tex`.
- `lean/`: Checked structural and algebraic Lean 4.19.0 companion (pinned Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`), containing the single standalone source (`Paper3_Lean_Companion.lean`, 45 proved theorem declarations across `Paper3.CommutatorConvention`, `Paper3.NormalCore`, `Paper3.SquareClassDescent`, and `Paper3.CoherentProjectors`), theorem inventory (`THEOREM_INVENTORY.json`), formalization map (`FORMALIZATION_MAP.md`), independent semantic audit (`INDEPENDENT_FORMAL_REVIEW.md`), verification report and logs (`VERIFICATION_REPORT.md`, `verification.json`, `verification.log`, `independent_verification.log`), pinned Lake configuration (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`), verification script (`verify.py`), and `SHA256SUMS.txt`.

> **Formalization scope note:** As documented in `lean/README.md`, `lean/FORMALIZATION_MAP.md`, and Section C.9 of `main.tex`, `lean/` is a checked structural and algebraic companion (proving the full normal-core lemma `Lemma 7.2` and its group-index cover bound, commutator-convention bridges, algebraic components of quadratic square-class descent, and exact Boolean persistent-projector invariants using only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`). It does not formalize the number-field algorithms, height/coordinate bounds, arithmetic selectors, event coverage, or the end-to-end reconstruction and polynomial bit-complexity theorems (`Theorems 4.1, 6.2, 7.1`).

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

With `elan`, Git, and Python 3 installed, run from `lean/`:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 verify.py
```

See `lean/README.md` and `lean/VERIFICATION_REPORT.md` for full reproduction details and checksum verification (`sha256sum -c SHA256SUMS.txt`).
