# Paper III Lean companion

This package contains a **checked structural and algebraic companion**, not a full formalization of the main Galois reconstruction or polynomial bit-complexity theorems.

The single source file `Paper3_Lean_Companion.lean` imports mathlib and contains 45 proved theorem declarations. The most substantial result is the manuscript's full normal-core lemma:

\[
R\triangleleft G,\quad N\triangleleft R,\quad [G,R]\subseteq Z(G),\quad
[G,R]/(N\cap[G,R])\text{ cyclic}
\quad\Longrightarrow\quad
[N:\operatorname{core}_G(N)]\le |(G/R)^{\mathrm{ab}}|.
\]

The proof constructs the quotient commutator pairing, proves its homomorphism laws and exact kernel, proves the finite cyclic character-count bound, and derives the index inequality. It does not assume an injection or inequality equivalent to its conclusion. A corollary proves the group-index calculation behind the manuscript's `D a n²` cover bound. The Galois correspondence and the construction of those fields are not formalized here.

## Verified content

| Namespace | Content |
| --- | --- |
| `Paper3.CommutatorConvention` | Equality of the subgroup commutators defined using the manuscript's and mathlib's conventions; equality of individual commutators under centrality. |
| `Paper3.NormalCore` | Bilinearity of central mixed commutators; the actual pairing into `Hom(G/R,C/(N∩C))`; exact kernel; cyclic character count; full normal-core bound; group-index cover bound; intersection with central subgroups. |
| `Paper3.SquareClassDescent` | Norm-square identity; usable sign choice; nonzero square-class witnesses; quadratic restriction kernel from explicit basis coordinates; descent into the lower field; preservation of square class by `(w−ρ(w))²`. |
| `Paper3.CoherentProjectors` | Exact Boolean selector support; preservation and intersection of all accepted constraints; one common quotient-and-character sheet; candidate existence under an explicit covering hypothesis; membership of the whole recorded vector in the image of a single event. |

`FORMALIZATION_MAP.md` gives the main theorem names and the exact assumptions. `INDEPENDENT_FORMAL_REVIEW.md` records a separate semantic audit of the group and algebra statements. `THEOREM_INVENTORY.json` lists all 45 theorem names.

## What is not proved here

The companion does not formalize number-field algorithms, order approximation, the general complex height-reset argument, lattice reduction or height bounds, arithmetic selectors and valuation precision, weighted traces and denominator estimates, ramification/support refinement, arithmetic event coverage, the complete recursive relation algorithm, marked Kummer reconstruction, or any of the three end-to-end reconstruction theorems and their polynomial bit bounds.

The projector theorems concern exact Boolean values after evaluation on a sheet. The arithmetic step relating finite-precision selectors and valuation-zero roots to those exact readings remains in the manuscript. Likewise, quadratic presentations and the indicated automorphisms are supplied as explicit algebraic data; this package does not construct them from a polynomial encoding. No finite example or test is used in place of a universal proof.

## Pinned environment

| Component | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.19.0` |
| mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Transitive dependencies | Exact revisions in `lake-manifest.json` |
| Verification wrapper | Python 3, standard library only |

The package does not include the toolchain or mathlib build cache. The recorded check reused the installed compiler and compiled mathlib at these exact revisions. The release source itself was submitted to Lean, rather than accepted because an old compiled companion existed.

## Reproduction

From this directory, with elan, Git, and Python 3 installed:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 verify.py
```

The first two commands obtain the pinned environment and mathlib artifacts. The checker then executes:

```bash
lake env lean Paper3_Lean_Companion.lean
```

`verify.py` checks the Lean version and installed mathlib commit, compiles the complete source again, requires a zero exit status without diagnostics, and validates the dependency audit printed for every theorem. It writes `verification.log` and `verification.json`; both identify the exact source SHA-256. The source file itself contains every `#check` and `#print axioms` command, so the theorem types and dependencies can also be inspected without the wrapper.

## Trust and interpretation

The printed theorem dependencies contain only Lean's standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`. There are no admitted proof obligations or custom mathematical axioms in these theorem dependency closures. The proofs include classical and noncomputable constructions; they are mathematical proof objects, not executable polynomial-time reconstruction routines.

Successful checking establishes the displayed Lean statements under their displayed mathematical hypotheses and the ordinary Lean/mathlib trust boundary. It does not certify the unformalized parts of the manuscript or make a claim about publication acceptance.
