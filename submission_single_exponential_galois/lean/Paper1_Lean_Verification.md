# Paper I — Lean companion verification report

## Result and scope

**The complete modular build, combined-source check, proof-dependency audits, and rejection tests passed. The verified dependency chain now runs from the actual interpolation expression and its bounded integer unit search through compatible field transport to the coefficient fixed field.**

This remains a partial formalization. The complete Galois reconstruction algorithm, the construction and identification of its actual fields and retained nonabelian groups, and the complete bit-complexity theorem are not Lean theorems in this package.

The project has **14 mathematical modules and 166 explicitly stated theorem declarations**. The two new modules are `ResolventTransport` and `CoefficientField`. The original twelve mathematical modules are unchanged. Counts describe the source inventory; they are not a measure of full-paper coverage or a count of independent new mathematical results.

The automatic audits check **283 theorem declarations**, including generated equation lemmas and auxiliaries, and **440 safe declarations**. The modular project and combined source both have 283 audited theorem declarations. Count agreement is checked; the wrapper does not compare every pair of declaration statements for semantic equality. The combined source has **2661 lines**.

## Observed environment and checks

| Item | Observed result |
|---|---|
| Lean | 4.19.0, release commit `6caaee842e94` |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Full verification runtime | 137.414 seconds |
| Modular build | PASS, 6.109 seconds |
| Combined source and automatic audit | PASS, 45.546 seconds |
| Modular axiom audit | PASS, 30.099 seconds |
| Module, combined-source and audit-source hashes | Match `SOURCE_MANIFEST.json` |
| Project-file hashes | All six required files present and verified |
| Installed Mathlib checkout | Actual HEAD matches the pin; tracked sources clean |
| Complete dependency inventories | Exported for modular and combined sources in JSON and TSV |

Machine-generated execution metadata, including its UTC timestamp, is in `verification/verification_summary.json`. The manuscript hash records the associated manuscript version; it is provenance, not a claim that Lean parsed or checked the TeX manuscript.

The six mandatory project hashes cover `Paper1.lean`, `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `prepare_bundle.py`, and `verify.py`. The manifest separately hashes each mathematical module, the combined source and audit source. The bundler checks that internal imports occur after their dependencies before concatenating the source without altering mathematical statements or proof text.

## Proof-dependency and rejection gates

| Gate | Result |
|---|---|
| Source hashes and exact required project-hash inventory | PASS |
| No admitted proofs, custom logical axioms, unsafe mathematical source declarations, or native-decision proofs | PASS |
| Pinned compiler and actual clean Mathlib checkout | PASS |
| Modular Lake build | PASS |
| Combined source typechecks and passes its automatic axiom audit | PASS |
| Modular axiom audit | PASS |
| Modular and combined audited theorem counts agree | PASS, both 283 |
| Wrapped dependency-list parser regression | PASS |
| Truncated dependency-list rejection regression | PASS |
| Added unused project axiom | Correctly rejected |
| Theorem depending on an external-namespace axiom | Correctly rejected |
| Admitted theorem | Correctly rejected |
| Native-decision theorem | Correctly rejected |

The four deliberately invalid proof probes reached the audit and were rejected with nonzero exit codes and its required failure marker. They existed only in temporary files; their logs record the rejection.

Every audited theorem and safe supporting declaration has transitive axiom dependencies contained in `propext`, `Classical.choice`, and `Quot.sound`. There are zero project-specific logical axioms, zero admitted proofs, and zero native-decision proofs in the delivered mathematical development. The inventory records each theorem's actual subset of the allowed foundations.

The generated environment contains **96 unsafe runtime implementation artifacts**. The audit reports them separately and excludes them from the logical inventory by Lean's declaration-safety metadata. It does not exempt declarations by name or permit extra logical axioms. Every theorem and its transitive dependencies remain audited. This is a logical dependency audit, not formal verification of Lean's compiler or generated runtime code.

## Newly completed resolvent-to-field dependency

For finite groups D and A, a field F, a homomorphism q:D→A, and nodes gamma:D→F, the package uses the actual group-algebra element

$$
R(T)=\sum_{h\in D}\left(\prod_{k\ne h}(T-\gamma(k))\right)[q(h)].
$$

The existing `UnitSearch` development defines its coefficient polynomials and convolution multiplication matrix. It proves that matrix evaluation acts as multiplication by R(t), that a nonzero determinant is equivalent to being a unit, and that the determinant has degree at most e(d−1), where d=|D| and e=|A|. At gamma(1) the interpolation witness proves nonvanishing. The finite nonroot theorem then gives an integer

$$
1\le t\le e(d-1)+1
$$

at which R(t) is a unit. Injectivity of gamma and characteristic zero are explicit; determinant degree, nonvanishing and unit existence are derived. This search theorem does not require A to be abelian.

### Actual covariance and transport

The new `ResolventTransport` module defines the actual coefficient ring homomorphism on the group algebra and proves its pointwise formula. Given a group action rho:D→Aut(F) with

$$
\rho(g)(\gamma(h))=\gamma(gh),
$$

it reindexes the interpolation products and sum to derive

$$
\rho(g)(R(t))=[q(g)^{-1}]R(t)
$$

for natural integer t. The translation equation is not supplied as a hypothesis.

For the product construction A is required to be abelian. `CoefficientField` receives a finite family of field embeddings phi_i:F→E into a finite Galois extension E/K. The explicit compatibility data satisfy

$$
\sigma\circ\phi_i=\phi_{\pi_\sigma(i)}\circ\rho(d_{\sigma,i}),
$$

where pi_sigma is a permutation of the index set. For the actual transported product

$$
W(t)=\prod_i\phi_i(R(t)),\qquad
s(\sigma)=\prod_i q(d_{\sigma,i})^{-1},
$$

the module derives the unit property and the covariance equation sigma(W)=[s(sigma)]W. Cancellation against W proves that s is a group homomorphism. No group or cocycle law for the chosen representatives is assumed separately.

### Coefficient stabilizer and fixed field

The coefficient field is the actual intermediate-field adjoin

$$
C=K(W_a:a\in A).
$$

Adjoin induction proves that fixing C is equivalent to fixing its displayed coefficients. Basis injectivity and unit cancellation then give

$$
\operatorname{Fix}_{\operatorname{Gal}(E/K)}(C)=\ker s.
$$

Only after this stabilizer equality is proved does the module use Mathlib's finite Galois correspondence to conclude

$$
C=E^{\ker s}.
$$

The terminal theorem `Paper1.CoefficientField.exists_small_parameter_with_fixedField` invokes the actual bounded integer unit search and derives the local unit, transported unit, total-shift homomorphism and fixed-field equality together. It does not take the local covariance, homomorphism law, coefficient stabilizer or field equality as premises.

`coefficientField_actions_eq_iff` also proves that two supplied ambient automorphisms agree on the whole coefficient field exactly when their total shifts agree. It is a restriction-compatibility criterion; it does not construct an extension or a labelled root lift.

## Existing support retained

The other modules retain their previously checked scopes: universal scalar and root-budget inequalities; the augmented-height recurrence; actual complex coefficient bounds for products of linear factors; primitive-element relative-minimal-polynomial coefficient generation; finite abelian correction identities; group-algebra cancellation; generic Goursat criteria; complex-disk arithmetic; a quadratic disk certificate; and integer recovery after a separate integrality premise.

In particular, the unrestricted-merged-size scalar result proves

$$
2md\le2^{mB}
$$

from m≥9, B≥1 and d≤m^B, with no hypothesis B≤m−2. The structural application of that numerical bound to the actual fiber groups remains outside Lean. The quadratic certificate proves pointwise square-root existence and uniqueness; it is not a proof of general polynomial Taylor–Rouché isolation.

## Remaining obligations

The new theorem closes a real dependency gap, but leaves the following mathematical identifications and algorithmic obligations explicit:

- Construct the manuscript's actual one- and two-block fields, primitive elements, quotient action, ambient normal field and class embeddings; prove their compatibility identity.
- Prove the local nonabelian straightening, pair-projection and retained-group structure, including alternating-section exclusion, and identify the total-shift kernel with that retained group.
- Prove retirement persistence, class independence and the global kernel statement for the actual constructed objects.
- Recover coefficients and labelled lifts in the chosen number-field representations, rather than only characterize the restrictions of supplied automorphisms.
- Connect the actual retained generators and their conjugates to the formal coefficient bounds, height recurrence and root-budget data.
- Formalize general root isolation, the complete deterministic algorithm and bit-operation cost model, or a refinement of the Python implementation into the formal operations.

These are boundaries of the Lean companion. This report does not claim that the written manuscript lacks proofs for those points, and it does not assign a manuscript quality score from formal theorem counts.

## Reproduction

Use the pinned environment from the extracted project directory:

```sh
lake exe cache get
python3 verify.py
```

To typecheck only the combined source:

```sh
lake env lean Paper1_Lean_Companion.lean
```

After authorized source edits, regenerate the combined source and provenance before rerunning verification:

```sh
python3 prepare_bundle.py
python3 verify.py
```

The package includes the modular and combined sources, lockfile, coverage map, scope review, complete theorem-dependency inventories, successful build logs, rejection logs and integrity hashes. Runtime dependency caches are excluded.
