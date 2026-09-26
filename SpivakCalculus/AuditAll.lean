/-
# Full axiom audit

Every declaration in the `Spivak` namespace is checked: its axioms must be among
`propext`, `Classical.choice` and `Quot.sound` (in particular no `sorryAx`).
-/
import SpivakCalculus
import SpivakCalculus.Fourth

open Lean Elab Command in
elab "#audit_spivak" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if (`Spivak).isPrefixOf name && !name.isInternal then acc.push name else acc
  let mut bad : Array (Name × Name) := #[]
  for name in names do
    let axs ← liftCoreM <| Lean.collectAxioms name
    for a in axs do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        bad := bad.push (name, a)
  if bad.isEmpty then
    logInfo m!"audited {names.size} declarations: all use only propext, Classical.choice, Quot.sound"
  else
    logError m!"{bad.size} declarations use other axioms: {bad.toList.take 50}"

#audit_spivak
