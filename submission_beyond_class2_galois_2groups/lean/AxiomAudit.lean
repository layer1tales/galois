import Paper4
import Lean

/-!
# Automatic axiom inventory for the Paper IV companion

This command enumerates the imported environment rather than relying on a list
of selected theorem names.  A namespace-component prefix test selects every
`Paper4` declaration, including private declarations after their names are
normalized. Every selected safe declaration, not just every theorem, is checked
with Lean's transitive `collectAxioms` traversal of the kernel environment.

The only permitted dependencies are the standard foundational axioms
`propext`, `Classical.choice`, and `Quot.sound`. Project logical axiom
declarations are rejected outright, even when unused; the module-origin check
also catches a safe axiom declared outside the `Paper4` namespace in a `Paper4`
source module.
Consequently `sorryAx`, native-decision trust axioms, and any additional
assumption cannot pass as a dependency of an audited declaration.

Lean also places unsafe compiler artifacts in the environment, including
lambda-lifting placeholders represented as unsafe axioms. They cannot occur in
kernel-checked proofs and are excluded using `ConstantInfo.isUnsafe`, never by
a name pattern. The number of unsafe declarations is reported separately.
All theorem declarations are safe and therefore included. If an excluded
unsafe axiom occurred in a safe declaration's transitive dependencies, it
would still be rejected: exclusion applies only to inventory entries, never
to the dependency check. This audit checks logical proofs rather than Lean's
generated executable code.

The command prints every discovered theorem and its axiom dependencies, then
prints a computed theorem count.  This is an audit of imported Lean proofs,
not a formalization of the full mathematical paper or the Python verifier.
-/

open Lean Elab Command

set_option maxHeartbeats 20000000

/-- Audit all imported Paper4 proofs and safe supporting declarations. -/
elab "audit_paper4" : command => do
  let env ← getEnv
  let projectNamespace : Name := `Paper4
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let inProjectNamespace := fun (name : Name) =>
    projectNamespace.isPrefixOf (privateToUserName name.eraseMacroScopes)
  let inProjectModule := fun (name : Name) =>
    match env.getModuleIdxFor? name with
    | none => false
    | some idx =>
      match env.header.moduleNames[idx]? with
      | none => false
      | some moduleName => projectNamespace.isPrefixOf moduleName

  let constants := env.constants.toList.toArray
  -- Unsafe compiler placeholders are not logical assumptions. Reject every
  -- project-owned logical axiom, including one never used by any theorem.
  for (name, info) in constants do
    if info.isAxiom && !info.isUnsafe && !(allowed.contains name) &&
        (inProjectNamespace name || inProjectModule name || (env.getModuleIdxFor? name).isNone) then
      throwError "AXIOM_AUDIT_FAILED: project axiom declaration {name}"

  let entries := (constants.filter fun entry => inProjectNamespace entry.1).qsort
    (fun left right => Name.quickLt left.1 right.1)
  if entries.isEmpty then
    throwError "AXIOM_AUDIT_FAILED: no Paper4 declarations were imported"

  let mut theoremCount : Nat := 0
  let mut declarationCount : Nat := 0
  let mut unsafeCount : Nat := 0
  for (name, info) in entries do
    if info.isUnsafe then
      unsafeCount := unsafeCount + 1
      continue
    let dependencies ← Lean.collectAxioms name
    let dependencies := dependencies.qsort Name.quickLt
    let forbidden := dependencies.filter fun dependency => !(allowed.contains dependency)
    unless forbidden.isEmpty do
      throwError "AXIOM_AUDIT_FAILED: {name} depends on forbidden axioms {forbidden.toList}"
    declarationCount := declarationCount + 1
    if info.isTheorem then
      theoremCount := theoremCount + 1
      logInfo m!"THEOREM {name} AXIOMS={dependencies.toList}"

  if theoremCount == 0 then
    throwError "AXIOM_AUDIT_FAILED: no Paper4 theorems were found"
  logInfo m!"DECLARATION_COUNT={declarationCount}"
  logInfo m!"UNSAFE_DECLARATION_COUNT={unsafeCount}"
  logInfo m!"AXIOM_AUDIT_OK: all dependencies are in {allowed.toList}"
  logInfo m!"THEOREM_COUNT={theoremCount}"

audit_paper4
