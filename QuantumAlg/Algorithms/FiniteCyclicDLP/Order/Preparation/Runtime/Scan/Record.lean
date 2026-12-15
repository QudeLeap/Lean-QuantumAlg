/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Scan
import all QuantumAlg.Core.Execution.Classical.Composition.Record
import all QuantumAlg.Core.Execution.Store.Read

/-! # Actual suffix scan store and full history
The true successive native right shifts retain each paid output. The
distinct word references ensure later instructions preserve earlier words.
-/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {capacity slots : Nat} (suffix : Fin (slots + 1) → CWriteRef ctx (.unsignedWord capacity))

/-- The chronological actual store and all native suffix outputs. -/
def suffixStepsRecordWith (allowAllocation : Bool) : (count : Nat) → (fits : count ≤ slots) →
    Store ctx → Store ctx × (suffixSteps (model := model) suffix count fits allowAllocation).Path
  | 0, _, store => (store, ())
  | count + 1, fits, store =>
      Circuit.sequenceStoreRecord (suffixSteps suffix count (by omega) allowAllocation)
        (BitWord.instruction (execution := model)
          (advanceSuffix (suffix ⟨count, by omega⟩) (suffix ⟨count + 1, by omega⟩))
          allowAllocation)
        (suffixStepsRecordWith allowAllocation count (by omega))
        (fun input => BitWord.instructionStep (execution := model)
          (advanceSuffix (suffix ⟨count, by omega⟩) (suffix ⟨count + 1, by omega⟩)) input
          allowAllocation)
        store

/-- The original ordinary-allocation caller uses the same native record. -/
abbrev suffixStepsRecord := suffixStepsRecordWith (model := model) suffix true

/-- The actual order copy and shifted records on the same store. -/
def suffixScanRecordWith (allowAllocation : Bool) (order : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) :
    Store ctx × (suffixScan (model := model) order suffix allowAllocation).Path :=
  Circuit.sequenceStoreRecord (BitWord.instruction (execution := model)
    (loadSuffix order (suffix 0)) allowAllocation) (suffixSteps suffix slots le_rfl allowAllocation)
    (fun input => BitWord.instructionStep (execution := model)
      (loadSuffix order (suffix 0)) input allowAllocation)
    (suffixStepsRecordWith suffix allowAllocation slots le_rfl) store

/-- Existing serial callers retain their previous public helper shape. -/
abbrev suffixScanRecord := suffixScanRecordWith (model := model) suffix true

variable (environment : model.Environment)

/-- Each actual suffix carries its chronological record and every incoming reference block. -/
lemma suffixSteps_executeWith (allowAllocation : Bool) (count : Nat) (fits : count ≤ slots) :
    ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (model.HiddenState × History)),
    (suffixSteps (model := model) suffix count fits allowAllocation).execute
      environment Reference state =
      state.mapClassical (fun entry =>
        let result := suffixStepsRecordWith (model := model) suffix allowAllocation count
          fits entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  induction count with
  | zero =>
      intro Reference History inst state
      exact (Circuit.execute_id_mapClassical (environment := environment)
        (allowAllocation := allowAllocation) Reference state).trans
          (ExecutionState.executionState_mapClassical_congr _ rfl)
  | succ count ih =>
      intro Reference History inst state
      let next := advanceSuffix (suffix ⟨count, by omega⟩) (suffix ⟨count + 1, by omega⟩)
      exact Circuit.execute_sequenceStoreRecord
        (suffixSteps suffix count (by omega) allowAllocation)
        (BitWord.instruction (execution := model) next allowAllocation) environment
        (suffixStepsRecordWith suffix allowAllocation count (by omega))
        (fun input => BitWord.instructionStep (execution := model) next input allowAllocation)
        (ih (by omega))
        (fun _ {_} _ current => BitWord.bitWord_instruction_execute
          (environment := environment) next current allowAllocation)
        Reference state

/-- The real seed copy and complete scan compose without changing persistent service state. -/
lemma suffixScan_executeWith (allowAllocation : Bool)
    (order : CInputRef ctx (.unsignedWord capacity))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (suffixScan (model := model) order suffix allowAllocation).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := suffixScanRecordWith (model := model) suffix allowAllocation order entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  Circuit.execute_sequenceStoreRecord
    (BitWord.instruction (execution := model) (loadSuffix order (suffix 0)) allowAllocation)
    (suffixSteps suffix slots le_rfl allowAllocation) environment
    (fun input => BitWord.instructionStep (execution := model) (loadSuffix order (suffix 0))
      input allowAllocation) (suffixStepsRecordWith suffix allowAllocation slots le_rfl)
    (fun _ {_} _ current => BitWord.bitWord_instruction_execute
      (environment := environment) (loadSuffix order (suffix 0)) current allowAllocation)
    (suffixSteps_executeWith suffix environment allowAllocation slots le_rfl) Reference state

/-- Exact arbitrary-reference execution for existing ordinary callers. -/
lemma suffixScan_execute (order : CInputRef ctx (.unsignedWord capacity))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (suffixScan (model := model) order suffix).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := suffixScanRecord (model := model) suffix order entry.1
        (result.1, (entry.2.1, (entry.2.2, result.2)))) :=
  suffixScan_executeWith suffix environment true order Reference state

private lemma suffixSteps_sameStore (allowAllocation : Bool) (count : Nat) (fits : count ≤ slots)
    (store : Store ctx) :
    (suffixStepsRecordWith (model := model) suffix allowAllocation count fits store).1 =
      (suffixStepsRecord (model := model) suffix count fits store).1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
    let op := advanceSuffix (suffix ⟨count, by omega⟩) (suffix ⟨count + 1, by omega⟩)
    change (suffixStepsRecordWith (model := model) suffix allowAllocation count
      (by omega) store).1.applyOp op = (suffixStepsRecord (model := model) suffix count
      (by omega) store).1.applyOp op
    rw [ih (by omega)]

/-- The no-allocation bank scan has the exact same Store behavior as the serial scan. -/
lemma suffixScan_sameStore (allowAllocation : Bool) (order : CInputRef ctx (.unsignedWord capacity))
    (store : Store ctx) :
    (suffixScanRecordWith (model := model) suffix allowAllocation order store).1 =
      (suffixScanRecord (model := model) suffix order store).1 :=
  suffixSteps_sameStore suffix allowAllocation slots le_rfl (store.applyOp (loadSuffix order
    (suffix 0)))

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
