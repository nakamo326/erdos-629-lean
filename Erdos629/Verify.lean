module

public meta import Lean
public meta import Lean.Util.CollectAxioms

/-!
# Erdos629.Verify

Axiom-verification utility for the Erdős Problem #629 formalization.
Provides the `#verify_proof` command, which fails compilation if a theorem depends on any
axiom outside Lean 4 + Mathlib's standard mathematical axioms
(`propext`, `Classical.choice`, `Quot.sound`) — catching `sorryAx`, custom axioms,
and `Lean.ofReduceBool` (`native_decide`).
-/

public meta section

namespace Erdos629

/-- Standard mathematical axioms accepted in Lean 4 + Mathlib4 proofs. -/
def standardAxioms : List Lean.Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

open Lean Elab Command in
/-- Verify that the given declaration depends only on Lean 4's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) and uses no `sorryAx`, custom axioms,
or `Lean.ofReduceBool`.

Example:
```lean
#verify_proof propertyBNumber_add_half_add_one_le_erdos629Number
```
-/
elab "#verify_proof " id:ident : command => do
  let name ← liftCoreM <| Elab.realizeGlobalConstNoOverloadWithInfo id
  let axioms ← liftCoreM <| Lean.collectAxioms name
  let unexpected := axioms.toList.filter fun ax => !(ax ∈ standardAxioms)
  if unexpected.isEmpty then
    logInfo m!"[OK] '{name}' uses only standard axioms: {axioms.toList}"
  else
    throwError m!"[NG] '{name}' depends on non-standard axiom(s): {unexpected}"

end Erdos629
