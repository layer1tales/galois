# Independent audit of the Paper III Lean companion

## Result and scope

The Lean companion establishes a general finite-group theorem from the paper,
the principal algebraic identities behind its quadratic square-class descent,
and the logical invariant behind persistent Boolean projectors. These are
universal theorems, not checks of finitely many examples. The companion does
**not** formally prove the reconstruction algorithms or their polynomial bit
complexity.

The files were checked with Lean `4.19.0`, toolchain
`leanprover/lean4:v4.19.0`, and mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
The principal `#print axioms` checks report only `propext`,
`Classical.choice`, and `Quot.sound`. There are no admitted proof obligations,
custom mathematical axioms, or hypotheses asserting the results to be proved.

## 1. Normal-core theorem: semantic audit

The main file `NormalCoreMain.lean` defines the character map rather than
assuming that a suitable injection exists. Its construction sends an element
`x : N` to the homomorphism on `G/R` obtained from its mixed commutators.
It proves multiplicativity in both variables using centrality. It proves that
the raw character vanishes on `R` using normality of `N` in `R`, so passage to
the quotient is justified.

The kernel identification is a proved equality of subgroups:

```lean
(pairing R N C hNR hNorm hMixed hC).ker = N.normalCore.subgroupOf N
```

The character-count bound is also proved. It embeds a finite cyclic target
into complex roots of unity and applies mathlib's proved finite abelian
duality theorem. This is a structural cardinality argument; the code does not
claim an efficient algorithm for choosing the duality equivalence.

The specialization `manuscript_normalCore_bound` has these mathematical
hypotheses and conclusion:

| Lean statement | Mathematical meaning |
| --- | --- |
| `[Group G] [Finite G]` | `G` is a finite group. |
| `[R.Normal]` | `R` is normal in `G`. |
| `[(N.subgroupOf R).Normal]` and `hNR : N ≤ R` | `N` is a subgroup normal in `R`. |
| `⁅(⊤ : Subgroup G), R⁆ ≤ Subgroup.center G` | The mixed commutator subgroup `[G,R]` is central. |
| `CentralTarget N C` | The quotient `C/(N ∩ C)`, represented within `C`. |
| `IsCyclic (CentralTarget N ⁅⊤, R⁆)` | The paper's cyclicity hypothesis on `[G,R]/(N ∩ [G,R])`. |
| `N.normalCore.relindex N` | `[N : core_G(N)]`; the relative-index argument order is correct. |
| `Nat.card (Abelianization (G ⧸ R))` | The order of `(G/R)^ab`. |

The conclusion is the manuscript's inequality

\[
[N:\operatorname{core}_G(N)]\le |(G/R)^{\mathrm{ab}}|.
\]

No hypothesis assumes the character-count inequality, the pairing's kernel,
an embedding of the desired quotient, or the normal-core bound itself.
The separate theorem `normalCore_inter_central` proves the paper's useful
identity `core_G(N) ∩ C = N ∩ C` when `C` is central.

The theorem `manuscript_degree_index_bound` additionally proves the exact
index consequence used in the small-cover argument. Under the same
hypotheses and `[R:N] ≤ n²`, it derives

\[
[G:\operatorname{core}_G(N)]
\le [G:R]\, |(G/R)^{\mathrm{ab}}|\, n^2.
\]

The tower-of-indices equalities are proved in Lean. The construction of
the local fields and the translation from these indices to field degrees
by Galois correspondence are not part of this theorem's formal statement.

### Commutator convention

The paper explicitly defines `[x,y] = x⁻¹y⁻¹xy`; mathlib defines
`⁅x,y⁆ = xyx⁻¹y⁻¹`. The file `CommutatorConvention.lean` supplies two bridges:

1. `subgroup_convention_eq` proves equality of the generated subgroup
   commutators in every group. Inversion preserves each subgroup, so the two
   conventions give the same generating set after replacing both arguments
   by their inverses.
2. `central_element_convention_eq` proves equality of the individual
   commutator elements whenever the mixed commutator is central. This
   applies to every value of the normal-core pairing under its hypotheses.

Thus both the mixed subgroup hypothesis and the actual pairing values
match the paper's convention.

## 2. Quadratic square-class descent: semantic audit

`SquareClassDescent.lean` uses an explicit definition

```lean
SameSquareClass x y := ∃ u, u ≠ 0 ∧ x = y * u ^ 2
```

It proves that this relation is reflexive, symmetric, and transitive.
The witnesses in the descent statements are actual nonzero square
multipliers, not an assumed equality in an uninterpreted quotient.

The `QuadraticPresentation` structure contains the following coordinate data:

| Field | Meaning |
| --- | --- |
| `radicand : F`, `root : K` | The quadratic radicand and its chosen root. |
| `root_sq` | `root² = algebraMap F K radicand`. |
| `spanning` | Every element is `u + v root` with `u,v` in `F`. |
| `independent` | A zero linear combination `u + v root` has `u = v = 0`. |

The last two fields say that `1, root` is an `F`-basis of `K`.
They are explicit degree-two coordinate data. They do not state or imply
the desired square-class conclusion by definition. The code derives that
conclusion by expanding the square, comparing the root coefficient
`2uv`, and using the nonvanishing of `2`. The code also proves that the
radicand is nonzero and not a square; those conclusions are not assumptions.

| Theorem | Verified mathematical content |
| --- | --- |
| `norm_square_identity` | If `z² = x σ(x)`, then `(x+z)² = x(x+σ(x)+2z)`. |
| `usable_norm_square_root` | For nonzero `x` in characteristic different from two, one of `z,-z` satisfies `x+z ≠ 0`. |
| `descent_same_square_class` | The resulting trace expression is nonzero and represents the class of `x`. |
| `descent_representative_fixed` | The trace expression is fixed by an involution if the norm root is fixed. |
| `square_in_extension_iff` | A lower-field element becomes a square exactly when it is a lower-field square or the radicand times a lower-field square. |
| `square_in_extension_iff_classes` | On nonzero elements, the restriction kernel consists precisely of the classes of `1` and the radicand. |
| `quadratic_norm_square_descent` | Under the quadratic automorphism, the trace expression is an actual lower-field element in the class of `x`. |
| `shortening_preserves_square_class` | For a nonfixed `w`, `(w−ρ(w))²` is a nonzero lower-field element with the radicand's square class. |

For the two theorems involving the nontrivial quadratic automorphism, an
`F`-algebra automorphism sending the root to its negative is provided as
data. The module does not construct this presentation and automorphism
from a number-field input encoding. The supplied objects correspond to
the explicit quadratic floor already used in the manuscript.

The shortening theorem proves the actual expression appearing in the
manuscript. It does not prove that a suitable `w` can be found in an
LLL-reduced order basis or that its coordinates have the claimed height.

## 3. Persistent projectors: semantic audit

`CoherentProjectors.lean` works with exact Boolean selector readings on a
sheet, valued in a field. The field is the value field at a geometric
sheet; it is not an assertion that the finite étale algebra itself is a
field. Consequently, the proof correctly uses absence of zero divisors
only after evaluating on a sheet.

It proves that a retained product is nonzero on a sheet if and only if
every recorded predicate is true on that same sheet. Appending later
constraints multiplies the existing projector. In particular, quotient
and character constraints have a joint witness whenever their combined
product has nonempty support. A covering family of next-coordinate
candidates contains a candidate preserving a surviving sheet.

`recorded_vector_mem_range` is formulated for arbitrary events, arbitrary
sheet maps, and arbitrary finite dependently typed coordinates. Given a
nonempty completed projector, it proves that the entire chosen vector
belongs to the image of a single event. The conclusion is derived from
the product, not assumed independently coordinate by coordinate.

The hypothesis that the completed projector has nonempty support is
explicit. The module does not prove that a characteristic polynomial has
a valuation-zero root exactly when the arithmetic selector leaves such
support, or that support refinement terminates. Those are separate
arithmetic steps in the paper.

## 4. Dependencies not covered by the Lean companion

The following remain mathematical arguments in the TeX manuscript, not
formally verified conclusions of this companion:

- Construction and bit complexity of small local closures and the
  finite étale algebra presentations.
- Number-field order approximation, local discriminant bounds, the
  general complex height reset, rational Gram approximation, LLL basis
  bounds, and coordinate-size estimates.
- Arithmetic selector constructions, valuation estimates, trace
  denominator accounting, witness-prime existence, support refinement,
  tame-inertia coverage, and the Frobenius and conjugation steps.
- The entire recursive square-class algorithm as a program, its
  relation-space bookkeeping, height recurrence, support invariant,
  and polynomial running time.
- Marked Kummer reconstruction, compatible base-moving lifts, and
  the group-generation arguments.
- The three main reconstruction theorems and their end-to-end
  deterministic polynomial bit bounds.

This boundary is essential: the checked normal-core theorem and algebraic
components strengthen auditability, but they are not a complete Lean
formalization of Paper III.

## 5. Combined release check

The reviewer independently ran the single combined
`Paper3_Lean_Companion.lean` source. Lean exited with code 0 and no warnings or
errors. All 45 theorem dependency reports were parsed and used only
`propext`, `Classical.choice`, and `Quot.sound`.
The checked source SHA-256 is
`9896198bc09b2f94b51045cd1759ebd11c4410b1e38e4ea38210f00a66d239af`.
The separate output is retained in `independent_verification.log`.
The reviewer also checked the combined source, formalization map, theorem
inventory, README, and verification wrapper; no further proof changes were
requested.
