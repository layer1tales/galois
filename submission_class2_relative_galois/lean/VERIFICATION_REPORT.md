# Paper III Lean verification

## Checked result

The complete `Paper3_Lean_Companion.lean` source compiled successfully with **exit code 0 and no compiler diagnostics**. Its 45 theorem declarations were all checked, and the printed dependency audit for every theorem was validated. The source has no admitted proof obligations or custom mathematical axioms. The only axioms in the theorem dependency closures are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

| Item | Recorded value |
| --- | --- |
| Verification time | `2026-12-14T20:00:53.261869+00:00` |
| Lean | `4.19.0`, compiler commit `6caaee842e94`, release build |
| Toolchain | `leanprover/lean4:v4.19.0` |
| mathlib commit | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Source lines | 921 |
| Theorem declarations and dependency audits | 45 |
| Source SHA-256 | `9896198bc09b2f94b51045cd1759ebd11c4410b1e38e4ea38210f00a66d239af` |
| Compiler command | `lake env lean Paper3_Lean_Companion.lean` |

## Mathematical coverage

**The normal-core lemma is fully proved as a finite-group theorem.** Under `R ◁ G`, `N ◁ R`, centrality of `[G,R]`, and cyclicity of `[G,R]/(N∩[G,R])`, the theorem `Paper3.NormalCore.manuscript_normalCore_bound` proves

\[
[N:\operatorname{core}_G(N)]\le |(G/R)^{\mathrm{ab}}|.
\]

The source constructs the commutator pairing, proves both homomorphism laws and the exact kernel, proves the cyclic-target character count from finite abelian duality, and derives the index inequality. It also proves the central-intersection identity and the group-index consequence behind the manuscript's `D a n²` cover bound. Separate proved identities reconcile the manuscript's commutator convention with mathlib's.

**The quadratic module proves algebraic components of square-class descent.** These include the norm-square identity and usable sign choice, explicit nonzero square-class witnesses, the restriction kernel for a genuine quadratic presentation, descent into the lower field, and preservation of the original radicand class by `(w−ρ(w))²`.

**The projector module proves the exact common-sheet invariant.** A retained product survives at a sheet exactly when all accepted predicates hold there. Quotient and character readings therefore retain one joint witness, and a completed coordinate vector belongs to the image of a single event. The support and coverage assumptions are explicit.

The theorem names, hypotheses, and manuscript correspondence are listed in `Paper3_Lean_Package/FORMALIZATION_MAP.md`. A separate semantic audit is included as `INDEPENDENT_FORMAL_REVIEW.md`.

## Boundary of the certificate

This is **not a formal proof of the three main reconstruction theorems or their polynomial bit-complexity bounds**. The companion does not formalize the number-field algorithms, order approximation, general complex height reset, height and coordinate estimates, arithmetic selectors and trace precision, support refinement, ramification/event coverage, the complete square-class recursion, or marked Kummer reconstruction. The field construction and Galois-correspondence interpretation of the group-index bound are also outside the source.

The 45 checks are universal theorem proofs under displayed hypotheses, rather than finite example tests. Classical and noncomputable proof constructions do not supply executable polynomial-time algorithms.

## Reproduction package

`Paper3_Lean_Package.zip` contains the identical standalone source, pinned `lean-toolchain`, `lakefile.toml`, exact dependency manifest, complete theorem inventory, formalization map, semantic review, verification script, raw compiler log, machine-readable dependency results, and file checksums. The toolchain and mathlib build cache are not bundled.

With elan, Git, and Python 3 installed, extract the package and run these commands in its directory:

```bash
elan toolchain install leanprover/lean4:v4.19.0
lake exe cache get
python3 verify.py
```

The wrapper reruns Lean on the entire source, checks the compiler and installed mathlib revisions, and validates all printed dependency results. The source contains the statement and axiom-audit commands, so its proof claims can also be inspected directly with Lean.
