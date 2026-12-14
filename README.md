# Algorithmic Galois Reconstruction — Manuscripts & Lean 4 Companions

François Soto · Google Gemini  
14 December 2026

This repository collects four self-contained manuscripts and their checked Lean 4.19.0 supporting-mathematics companions on explicit-field **labelled Galois group reconstruction** over $\mathbb{Q}$ and explicit number fields — spanning classification-free single-exponential reconstruction in full generality and polynomial-time reconstruction in structured regimes (abelian, class-two, structured relative $2$-extensions, and $2$-groups with a small-index abelian normal subgroup), together with explicit obstructions and scope boundaries.

## Papers & Zenodo Preprints

| Paper | Title | Regime & Complexity | Manuscript | Lean 4 Companion | Zenodo Preprint |
| --- | --- | --- | --- | --- | --- |
| [**Paper I**](submission_single_exponential_galois/) | *Alternating Kernels and Two-Block Galois Reconstruction* | General squarefree $f \in K_0[X]$; deterministic $2^{O(n)}\operatorname{poly}(d_0, \log(2H_{K_0}), \log(2H_f))$ | [PDF](submission_single_exponential_galois/main.pdf) (32 pp.) · [TeX](submission_single_exponential_galois/main.tex) · [Bib](submission_single_exponential_galois/references.bib) | [lean/](submission_single_exponential_galois/lean/) (166 theorems, 14 modules) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25211393.svg)](https://doi.org/10.5281/zenodo.25211393)<br>[All versions](https://doi.org/10.5281/zenodo.25211392) |
| [**Paper II**](submission_abelian_galois_polytime/) | *Direct Reconstruction and Local Arithmetic of Abelian Galois Groups* | Abelian $G = \operatorname{Gal}(L/\mathbb{Q})$; unconditional deterministic $\operatorname{poly}(n, \log(2H))$ (+ local $D_p, I_p, \operatorname{Frob}_p$ in $\operatorname{poly}(n, \log(2H), \log p)$) | [PDF](submission_abelian_galois_polytime/main.pdf) (22 pp.) · [TeX](submission_abelian_galois_polytime/main.tex) · [Bib](submission_abelian_galois_polytime/references.bib) | [lean/](submission_abelian_galois_polytime/lean/) (140 theorems, 12 modules) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25212047.svg)](https://doi.org/10.5281/zenodo.25212047)<br>[All versions](https://doi.org/10.5281/zenodo.25212046) |
| [**Paper III**](submission_class2_relative_galois/) | *Deterministic Galois Reconstruction for Class-Two Groups and Structured Relative 2-Extensions* | Absolute class $\le 2$ ($\operatorname{poly}(n, h_f)$); relative abelian $2$-kernel or $[G, R] \subseteq Z(G)$ over explicit normal base $E$ ($\operatorname{poly}(n, h_f, D, b_E)$) | [PDF](submission_class2_relative_galois/main.pdf) (39 pp.) · [TeX](submission_class2_relative_galois/main.tex) · [Bib](submission_class2_relative_galois/references.bib) | [lean/](submission_class2_relative_galois/lean/) (45 theorems, 4 namespaces) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25212667.svg)](https://doi.org/10.5281/zenodo.25212667)<br>[All versions](https://doi.org/10.5281/zenodo.25212666) |
| [**Paper IV**](submission_beyond_class2_galois_2groups/) | *Polynomial Quadratic Signatures with an Abelian Normal Subgroup* | Marked $2$-group overgroup $P \le S_n$ with supplied $U \triangleleft P$ of index $q = [P : U]$; expected $\operatorname{poly}(n, h, q)$ (+ unbounded-class family & local-gluing obstruction) | [PDF](submission_beyond_class2_galois_2groups/main.pdf) (13 pp.) · [TeX](submission_beyond_class2_galois_2groups/main.tex) · [Bib](submission_beyond_class2_galois_2groups/references.bib) | [lean/](submission_beyond_class2_galois_2groups/lean/) (54 theorems, 4 modules) | [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25213142.svg)](https://doi.org/10.5281/zenodo.25213142)<br>[All versions](https://doi.org/10.5281/zenodo.25213141) |

## Series Overview

### [Paper I — Alternating Kernels and Two-Block Galois Reconstruction](submission_single_exponential_galois/)
- **Preprint (v1.0):** [`10.5281/zenodo.25211393`](https://doi.org/10.5281/zenodo.25211393) · **All versions:** [`10.5281/zenodo.25211392`](https://doi.org/10.5281/zenodo.25211392)
- Develops an explicit-field, classification-free deterministic Galois reconstruction algorithm built on two components: an alternating-kernel structure at block cuts of degree $m \ge 9$ (`Theorem 4.4`, `Theorem 8.2`) and a two-block arithmetic realization (`Theorem 6.1`) recovering the fixed quotient field $E = \Omega^S$ from a two-block intersection and a single group-algebra unit per class.
- Achieves $2^{O(n)}\operatorname{poly}(d_0, \log(2H_{K_0}), \log(2H_f))$ bit complexity for any squarefree $f \in K_0[X]$ of degree $n = \sum_s n_s$ over an explicit degree-$d_0$ number field (`Theorem 1.1`, `Corollary 1.2`, `Theorem 9.1`), maintaining relative field degrees at most $6^n / \prod_s 3(n_s + 1)$ and disjoint-root height accounting (`Lemma 9.4`). As noted in Section 1, the general single-exponential complexity class is shared with Güneş (`doi:10.5281/zenodo.25187306`).

### [Paper II — Direct Reconstruction and Local Arithmetic of Abelian Galois Groups](submission_abelian_galois_polytime/)
- **Preprint (v1.0):** [`10.5281/zenodo.25212047`](https://doi.org/10.5281/zenodo.25212047) · **All versions:** [`10.5281/zenodo.25212046`](https://doi.org/10.5281/zenodo.25212046)
- Proves unconditional deterministic polynomial-time algorithms for abelian splitting fields $L/\mathbb{Q}$ of squarefree $f \in \mathbb{Z}[X]$ even when $[L : \mathbb{Q}]$ is exponential in $n$: direct recognition and labelled reconstruction with a minimum-cardinality independent basis of size $d(G) \le \lfloor n/2 \rfloor$ (`Theorem 1`), local decomposition group $D_p$, full inertia group $I_p$, and arithmetic Frobenius at every supplied prime $p$ using auxiliary fields of degree at most $n^4$ without factoring over $\mathbb{F}_p$ (`Theorem 2`), and structural, intersection, relative-kernel, and supplied-prime conductor outputs (`Theorem 3`), alongside a separate ERH baseline comparison (`Propositions 6 & 13`).

### [Paper III — Deterministic Galois Reconstruction for Class-Two Groups and Structured Relative 2-Extensions](submission_class2_relative_galois/)
- **Preprint (v1.0):** [`10.5281/zenodo.25212667`](https://doi.org/10.5281/zenodo.25212667) · **All versions:** [`10.5281/zenodo.25212666`](https://doi.org/10.5281/zenodo.25212666)
- Establishes deterministic polynomial bit-complexity labelled reconstruction on certified complex root disks via a common coherent persistent-projector arithmetic engine (`Proposition 3.1`) and height-controlled square-class descent (`Proposition 5.1`): absolute nilpotent class $\le 2$ (`Theorem 4.1`), relative abelian $2$-group kernel over an explicit normal base $E \subset K$ (`Theorem 6.2`), and nonabelian relative $2$-group kernel with central relative commutators $[G, R] \subseteq Z(G)$ (`Theorem 7.1`, `Lemma 7.2`).
- Documents explicit scope boundaries including an obstruction to invariant-extension filtering in Frattini character evaluation (`Proposition A.2`) and an explicit splitting-field fallback (`Theorem A.5`); arbitrary relative class-two reconstruction remains open.

### [Paper IV — Polynomial Quadratic Signatures with an Abelian Normal Subgroup](submission_beyond_class2_galois_2groups/)
- **Preprint (v1.0):** [`10.5281/zenodo.25213142`](https://doi.org/10.5281/zenodo.25213142) · **All versions:** [`10.5281/zenodo.25213141`](https://doi.org/10.5281/zenodo.25213141)
- Works in a marked-overgroup model $(P, U)$ where $P \le S_n$ is a permutation $2$-group containing $G = \operatorname{Gal}(f)$ and $U \triangleleft P$ is a supplied normal abelian subgroup of index $q = [P : U]$. Fourier coordinates on $U$-orbits, distinct-exponent transfer, formal cyclotomic coefficient extraction, and factoring-free square-class relations reconstruct the marked group $G$ (`Theorem 2.1`, `Proposition 5.1`) and an explicit normal abelianizing base field $K = L^{G \cap D}$ of degree at most $q$ (`Theorem 6.1`) in expected $\operatorname{poly}(n, h, q)$ bit operations.
- Gives sharper $O(m^2)$-gate hereditary circuits and a degree-$2m$ normal-base resolvent for an unbounded-class parity-shear family of degree $4m$ and nilpotency class $m$ (`Proposition 7.1`, `Theorem 7.2`), isolates a GRH-conditional Frobenius-generation prime bound (`Theorem 8.1`), and constructs a degree-12 arithmetic counterexample proving that local compatibility on all proper subcompositums fails to certify global Frobenius-class membership (`Theorem 9.1`). Universal polynomial-time reconstruction for arbitrary finite $2$-groups is explicitly not claimed (`Section 10`).

## Formalization Scope

> **Important scope note:** Each `lean/` directory is a **compiled partial formalization of supporting algebraic, group-theoretic, and structural mathematics** — not a machine-checked proof of the complete reconstruction algorithms, number-field arithmetic pipelines, analytic bounds, or end-to-end bit-complexity theorems.

Across all four companions:
- **405 explicit theorem declarations** (Paper I: `166`, Paper II: `140`, Paper III: `45`, Paper IV: `54`), each with statement-level coverage tables and explicit exclusion lists in its `lean/FORMALIZATION_MAP.md`.
- **Uniform pinned environment:** Lean `v4.19.0` (`leanprover/lean4:v4.19.0`) and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- **Axiom hygiene:** Every audited declaration depends exclusively on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` custom axioms, `0` `sorry`/admitted proofs, and `0` `native_decide` proofs.

## Repository Layout

Each submission directory follows the same self-contained layout:

```text
submission_<paper>/
├── README.md          # Per-paper overview, Zenodo DOI, file hashes, and reproduction guide
├── main.tex           # Self-contained LaTeX source (inline bibliography, no external .sty)
├── main.pdf           # Compiled manuscript PDF
├── references.bib     # BibTeX mirror of the inline bibliography
└── lean/              # Pinned Lean 4.19.0 companion, FORMALIZATION_MAP.md, verify.py, logs, and SHA-256 checksums
```

## Building the Manuscripts

Every `main.tex` is completely self-contained (inline bibliography, no external `.sty`/`.bib` dependencies). From any paper directory, compile with Tectonic or two passes of `pdflatex`:

```bash
tectonic main.tex
```

or

```bash
pdflatex main.tex && pdflatex main.tex
```

## Reproducing the Lean 4 Companions

With `elan`, Git, and Python 3 installed (`lean-toolchain` selects `leanprover/lean4:v4.19.0` automatically), run from any paper's `lean/` directory:

```bash
lake exe cache get
python3 verify.py
```

Package checksums can be checked from each `lean/` directory via:
- **Paper I:** `sha256sum -c SHA256SUMS.txt`
- **Paper II:** `sha256sum -c SHA256SUMS`
- **Paper III:** `sha256sum -c SHA256SUMS.txt`
- **Paper IV:** `sha256sum -c PACKAGE_SHA256SUMS.txt`

See each paper's `lean/README.md` and `lean/FORMALIZATION_MAP.md` for full verification logs, theorem inventories, and scope boundaries.
