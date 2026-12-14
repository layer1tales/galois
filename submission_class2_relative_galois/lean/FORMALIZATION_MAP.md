# Formalization map for Paper III

This map separates complete theorem coverage from algebraic or logical components of larger manuscript arguments. The authoritative statements are the theorem types printed in `verification.log` and the source itself.

## 1. Complete normal-core lemma (`ca:core`)

The main result is `Paper3.NormalCore.manuscript_normalCore_bound`.

Its mathematical input is a finite group `G`, a normal subgroup `R`, a subgroup `N ≤ R` normal in `R`, centrality of `C₀ = [G,R]`, and cyclicity of `C₀/(N ∩ C₀)`. Its conclusion is

\[
[N:\operatorname{core}_G(N)]\le |(G/R)^{\mathrm{ab}}|.
\]

There is no hypothesis about the pairing's kernel, the existence of the required injection, a character-count inequality, or the desired index bound. Those facts are proved.

| Theorem or definition | Content |
| --- | --- |
| `commutator_mul_right`, `commutator_mul_left` | Centrality gives multiplicativity in both arguments. |
| `rawCharacter` | Constructs `g ↦ [x,g] mod (N∩C)` for a fixed `x ∈ N`. |
| `relative_subgroup_in_kernel` | Normality of `N` in `R` makes this character trivial on `R`. |
| `quotientCharacter` | Descends the actual character to `G/R`. |
| `pairing` | Constructs the homomorphism `N → Hom(G/R,C/(N∩C))`. |
| `pairing_kernel_eq` | Proves that its kernel equals the normal core, viewed as a subgroup of `N`. |
| `card_cyclic_characters_le` | Proves `|Hom(Q,K)| ≤ |Qᵃᵇ|` for finite `Q` and finite cyclic `K`. |
| `normalCore_index_le` | Combines the proved kernel and character count for a central subgroup containing `[R,G]`. |
| `manuscript_normalCore_bound` | Specializes exactly to `C₀=[G,R]`. |
| `normalCore_inter_central` | Proves `core_G(N) ∩ C = N ∩ C` when `C` is central. |

These names are in the namespace `Paper3.NormalCore`. The character-count proof embeds the cyclic target into complex roots of unity and invokes mathlib's finite abelian duality theorem. That imported theorem is a proof dependency, not an additional mathematical axiom. The source's axiom audit traverses those dependencies.

### Representation of the hypotheses

`N.subgroupOf R` is the preimage of `N` under inclusion `R → G`. The normality instance `[(N.subgroupOf R).Normal]`, together with `N ≤ R`, therefore means `N ◁ R`.

`CentralTarget N C` is the actual quotient group `C ⧸ N.subgroupOf C`, which represents `C/(N∩C)`. The local instance in the exact theorem statement supplies commutative multiplication on the central subgroup. It adds no substantive mathematical hypothesis.

Mathlib's `H.relindex K` is the index of `H∩K` in `K`. Consequently, `N.normalCore.relindex N` is `[N:core_G(N)]`, with the required order of arguments. `[Finite G]` ensures that every cardinality and index used here has its finite meaning.

### Commutator conventions

The manuscript uses `x⁻¹y⁻¹xy`; mathlib uses `xyx⁻¹y⁻¹`. The bridge is formally proved, rather than left as an informal convention change:

- `Paper3.CommutatorConvention.subgroup_convention_eq` proves equality of the generated subgroup commutators in every group.
- `Paper3.CommutatorConvention.central_element_convention_eq` proves equality of the actual elements when the mixed commutator is central.

Both the subgroup hypothesis and the values of the pairing therefore match the manuscript.

### Group-index consequence of (`ca:degree`)

`Paper3.NormalCore.manuscript_degree_index_bound` additionally assumes `[R:N] ≤ n²` and proves

\[
[G:\operatorname{core}_G(N)]
\le [G:R]\,|(G/R)^{\mathrm{ab}}|\,n^2.
\]

This verifies the group-index calculation used for the `D a n²` field-degree bound. The field construction, its complexity, and the application of Galois correspondence are outside this source.

## 2. Algebraic components of square-class descent (`prop:sqtower`)

All names in this section have namespace `Paper3.SquareClassDescent`.

The transparent relation `SameSquareClass x y` means that `x = y u²` for an explicitly quantified nonzero multiplier `u`. Reflexivity, symmetry, and transitivity are proved.

| Theorem | Verified claim |
| --- | --- |
| `norm_square_identity` | `z²=xσ(x)` implies `(x+z)²=x(x+σ(x)+2z)`. |
| `usable_norm_square_root` | If `x≠0` and `2≠0`, one of `z,-z` satisfies the same norm-square equation and makes `x+z` nonzero. |
| `descent_same_square_class` | The trace expression is nonzero and has the square class of `x`, with an explicit witness. |
| `descent_representative_fixed` | An involution fixes the descended trace expression when it fixes the chosen norm root. |
| `square_in_extension_iff` | A lower-field element is a square upstairs exactly when it is a square below or the radicand times a square below. |
| `square_in_extension_iff_classes` | For nonzero elements, the restriction kernel is exactly the classes of `1` and the radicand. |
| `radicand_not_square` | Independence of the quadratic coordinates forces the radicand to be nonsquare. |
| `quadratic_norm_square_descent` | The norm-square identity produces an actual lower-field element representing the class of `x`. |
| `shortening_preserves_square_class` | For a nonfixed `w`, `(w−ρ(w))²` is a nonzero lower-field element with the original radicand square class. |

`QuadraticPresentation` supplies a radicand `a`, a root `r`, the equation `r²=a`, spanning by `1,r`, and linear independence of `1,r`. These are ordinary degree-two coordinate data. The square-class kernel is derived from expansion and coefficient comparison; it is not a field of the input structure.

The norms and traces are used in their quadratic product and sum forms `xσ(x)` and `x+σ(x)`. A supplied base-linear automorphism sending `r` to `−r` provides the involution needed by descent and shortening. The source does not construct this automorphism or the coordinate presentation from an input polynomial.

The algebraic kernel and shortening statements do not establish the full recursion's relation-space bookkeeping, number-field factorization cost, height reset, ramification-support invariant, or uniform running time. In particular, the shortening theorem assumes a nonfixed element `w`; it does not assume or conclude that `w` has small coordinates, nor that a lattice algorithm finds it efficiently.

## 3. Logical component of coherent event reading (`ar:protocol`)

All names in this section have namespace `Paper3.CoherentProjectors`.

The selector is the exact field-valued indicator of a predicate on a sheet. A persistent projector is the product of all accepted indicators. The value field models evaluation at one sheet; it does not replace a disconnected étale algebra by a field.

| Theorem | Verified claim |
| --- | --- |
| `persistentProjector_ne_zero_iff` | Nonvanishing at a sheet is equivalent to every recorded predicate holding at that same sheet. |
| `persistentProjector_eq_one_iff` | The value on a surviving sheet is exactly one. |
| `persistentProjector_append` | Later constraints multiply the retained product. |
| `completed_run_has_common_sheet` | Nonempty completed support is equivalent to one common witness for all recorded constraints. |
| `quotient_and_character_common_sheet` | Quotient and character constraints share a single witness when the combined product survives. |
| `next_candidate_exists` | A family covering every sheet has an admissible next candidate on surviving support. |
| `accepted_extension_preserves_witness` | An accepted extension preserves all earlier constraints. |
| `recorded_vector_mem_range` | A completed vector belongs to the image of one actual event, rather than merely having individually attainable coordinates. |

The nonempty-support and candidate-coverage hypotheses are displayed explicitly. The source proves their consequences; it does not establish those hypotheses from characteristic polynomials, local valuations, composite support blocks, weighted traces, or finite-precision selectors. Tame-inertia and Frobenius coverage are outside this model.

## 4. Audit interpretation

The combined source has 45 theorem declarations. Every theorem type and axiom dependency list is printed during verification. `verification.json` records the source SHA-256 and the complete per-theorem dependency result. Only `propext`, `Classical.choice`, and `Quot.sound` occur.

The three reconstruction theorems and their deterministic polynomial bit bounds remain mathematical arguments in the manuscript. This companion provides a fully checked normal-core theorem and specific checked components of the larger arguments; it is not a formal certificate of the entire paper.
