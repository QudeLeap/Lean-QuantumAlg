/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Comparison.History
import all QuantumAlg.Core.Execution.Instrument.Comparison.Conditional.History
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Substituting equivalent children of an actual stored-bit conditional -/

namespace QuantumAlg.Circuit

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
  {leftAllocation rightAllocation : Bool} (environment : model.Environment)

/-- The real bit selects the matching actual child in both executions. -/
lemma SameOutcomes.ifBitStore (input : CInputRef pre .bit)
    {yes no : Circuit model pre post leftAllocation}
    {original previous : Circuit model pre post rightAllocation}
    (sameYes : SameOutcomes environment (left := yes) (right := original) (fun _ => ()) (fun _ =>
      ()))
    (sameNo : SameOutcomes environment (left := no) (right := previous) (fun _ => ()) (fun _ =>
      ())) :
    SameOutcomes environment (left := Circuit.ifBit input yes no)
      (right := Circuit.ifBit input original previous) (fun _ => ()) (fun _ => ()) := by
  intro Reference History _ state
  apply ExecutionState.ext
  intro result
  apply DensityOperator.ext
  let read (store : Store pre) := (store.read input).toBool
  let first := conditionalPreserving_keptBlock read
    (interpret yes environment Reference) (interpret no environment Reference) state result
  let second := conditionalPreserving_keptBlock read
    (interpret original environment Reference) (interpret previous environment Reference)
      state result
  refine first.trans (?_ : _ = _)
  refine Eq.trans ?_ second.symm
  apply Finset.sum_congr rfl
  intro choice _
  let selected := state.selectClassical (fun entry => read entry.1) choice
  cases choice with
  | false => exact congrArg (fun output => (output.block result).matrix) (sameNo Reference selected)
  | true => exact congrArg (fun output => (output.block result).matrix) (sameYes Reference selected)

end

end QuantumAlg.Circuit
