# Paper I — Alternating Kernels and Two-Block Galois Reconstruction (Revised 14 December 2026)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25211393.svg)](https://doi.org/10.5281/zenodo.25211393)

*An explicit-field construction with single-exponential complexity*  
François Soto · Google Gemini  
**Zenodo Preprint (v1.0):** [`10.5281/zenodo.25211393`](https://doi.org/10.5281/zenodo.25211393) · **All versions:** [`10.5281/zenodo.25211392`](https://doi.org/10.5281/zenodo.25211392)

## Overview

This directory contains the revised 14 December 2026 manuscript for Paper I together with its scoped partial Lean 4 formalization companion.

The paper develops an explicit-field approach to Galois reconstruction built on two components:

1. **Alternating-kernel structure (`Theorem 4.4`):** At a block cut of degree $m \ge 9$, excluding $A_{m-1}$ as a section of the constituent fiber group $H$ yields a normal subgroup $S = K_D \rtimes A_m \triangleleft \Gamma$ of index at most $2|H|$ (with unrestricted merged block size), characteristic in $\Gamma^+$ and persistent across multi-degree retirement stages (`Theorem 8.2`).
2. **Two-block arithmetic realization (`Theorem 6.1`):** Constructs the fixed quotient field $E = \Omega^S$ from the two-block intersection $F_0 = F_1^+ \cap F_2^+$ and a single group-algebra unit $W = \prod_j \phi_j(\mathcal{R}(t)) \in \Omega[D^{\mathrm{ab}}]$ recovered from one integer polynomial $P_W \in \mathbb{Z}[X]$ per class, supplying single-coordinate corrections for compatible labelled lifts.

As a global consequence (`Theorem 1.1`, `Corollary 1.2`, `Theorem 9.1`), for any squarefree polynomial $f \in K_0[X]$ of degree $n = \sum_s n_s$ over an explicit degree-$d_0$ number field $K_0/\mathbb{Q}$, the classification-free deterministic algorithm computes certified root isolating disks, at most $n - 1$ generators of the labelled Galois group, its exact binary order, and a strong generating set in $2^{O(n)}\operatorname{poly}(d_0, \log(2H_{K_0}), \log(2H_f))$ bit operations, with maintained normal/quotient and one-/two-block fields of relative degree at most $6^n / \prod_s 3(n_s + 1)$ and retained-generator heights controlled by a disjoint-root charge (`Lemma 9.4`). As noted explicitly in Section 1 (*Comparison and scope*), the general single-exponential complexity class is shared with Güneş (v2.1, `doi:10.5281/zenodo.25187306`); the contribution here is the section-based alternating-kernel and two-block construction together with its maintained-field ceiling, height accounting, and squarefree variable-base assembly.

## Directory Contents

- `main.tex`: Self-contained revised LaTeX source (14 December 2026, SHA-256 `c435f97628cd11b960ef422264e9eba3fab623ca92bbbb6dfa8ef7faa09f0790`, matching `lean/SOURCE_MANIFEST.json`).
- `main.pdf`: Compiled 32-page PDF of the revised manuscript.
- `references.bib`: BibTeX mirror of the 14 inline `\bibitem` entries in `main.tex`.
- `lean/`: Scoped partial Lean 4.19.0 formalization companion (pinned Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`), comprising 14 mathematical modules (`166` explicit theorem declarations; `283` audited declarations including generated lemmas), combined standalone source (`Paper1_Lean_Companion.lean`), automated axiom audit (`AxiomAudit.lean`), formalization map & scope reviews (`FORMALIZATION_MAP.md`, `INDEPENDENT_SCOPE_REVIEW.md`, `EXTENSION_SCOPE_REVIEW.md`), recorded verification logs (`verification/`), `SOURCE_MANIFEST.json`, and `SHA256SUMS.txt`.

> **Formalization scope note:** As documented in `lean/README.md` and `lean/FORMALIZATION_MAP.md`, `lean/` is a compiled partial formalization of supporting mathematics (connecting the actual interpolation expression and bounded integer unit search through compatible field transport to the finite Galois fixed-field identity, alongside height/degree inequalities, Goursat criteria, complex-disk certificates, and integer recovery). The complete universal reconstruction algorithm and full bit-complexity theorem are not claimed as Lean theorems.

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
lake build
python3 verify.py
```

See `lean/README.md` and `lean/Paper1_Lean_Verification.md` for full reproduction details and checksum verification (`sha256sum -c SHA256SUMS.txt`).
