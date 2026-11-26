import Wowii61
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let checked : Nat ← (← getEnv).constants.foldM (init := 0) fun count name info => do
    if !(`Wowii61).isPrefixOf name then
      return count
    match info with
    | .axiomInfo _ => throwError "Unexpected project axiom: {name}"
    | .thmInfo _ =>
      for axiomName in ← Lean.collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on unexpected axiom {axiomName}"
      return count + 1
    | _ => return count
  if checked == 0 then
    throwError "No Wowii61 theorems were audited"
  logInfo m!"Checked axioms of {checked} Wowii61 theorems."
