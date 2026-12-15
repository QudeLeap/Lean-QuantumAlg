/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Core.Algorithm.ExecutionState
import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Algorithm.ExecutionState.Unitary

/-!
# Complete unitary records on supported input Stores

The predicate only restricts positive input blocks. The execution, full returned
Store, service state, arbitrary Reference and every real chronological path stay
in the equation. Sequential composition transports support through the first
stage's actual record before applying the second stage. No runtime circuit is
constructed from a Store or from the mathematical operator function.
-/

namespace QuantumAlg.Circuit

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {allowAllocation : Bool}

/-- Every supported joint input has the same complete actual record and Store-selected unitary. -/
def HasStoreUnitaryRecordOn (allowed : Store ctx → Prop)
    (body : Circuit model ctx ctx allowAllocation)
    (record : Store ctx → Store ctx × body.Path)
    (operator : Store ctx → UnitaryOperator ctx.register)
    (environment : model.Environment) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)),
    (∀ entry, 0 < (state.block entry).mass → allowed entry.1) →
      ExecutesStoreUnitaryRecord body record operator environment Reference state

/-- Every positive output has the property of its actual recorded input; merged fibers remain. -/
lemma HasStoreUnitaryRecordOn.output_supported {allowed after : Store ctx → Prop}
    {body : Circuit model ctx ctx allowAllocation}
    {record : Store ctx → Store ctx × body.Path}
    {operator : Store ctx → UnitaryOperator ctx.register} {environment : model.Environment}
    (actual : HasStoreUnitaryRecordOn allowed body record operator environment)
    (preserves : ∀ store, allowed store → after (record store).1)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (supported : ∀ entry, 0 < (state.block entry).mass → allowed entry.1) :
    ∀ result, 0 < ((body.execute environment Reference state).block result).mass →
      after result.1 := by
  intro result positive
  have equation := actual Reference state supported
  rw [equation] at positive
  obtain ⟨entry, mapped, originalPositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff
      (state.applyUnitary fun item => UnitaryOperator.prodTensor (operator item.1)
        (1 : UnitaryOperator Reference))
      (fun item => let next := record item.1
        (next.1, (item.2.1, (item.2.2, next.2)))) result).mp positive
  have beforePositive : 0 < (state.block entry).mass := by
    simpa only [ExecutionState.applyUnitary_block_mass] using originalPositive
  exact Eq.mp (congrArg after (congrArg Prod.fst mapped))
    (preserves entry.1 (supported entry beforePositive))

/-- A proved operator identity on allowed Stores changes no classical record or quantum block. -/
lemma HasStoreUnitaryRecordOn.congr_operator {allowed : Store ctx → Prop}
    {body : Circuit model ctx ctx allowAllocation}
    {record : Store ctx → Store ctx × body.Path}
    {first second : Store ctx → UnitaryOperator ctx.register} {environment : model.Environment}
    (actual : HasStoreUnitaryRecordOn allowed body record first environment)
    (same : ∀ store, allowed store → first store = second store) :
    HasStoreUnitaryRecordOn allowed body record second environment := by
  intro Reference History historyFinite state supported
  have changed := ExecutionState.applyUnitary_congr_on_positive state
    (fun entry => UnitaryOperator.prodTensor (first entry.1) (1 : UnitaryOperator Reference))
    (fun entry => UnitaryOperator.prodTensor (second entry.1) (1 : UnitaryOperator Reference))
    (fun entry positive => congrArg
      (fun operator => UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
      (same entry.1 (supported entry positive)))
  exact (actual Reference state supported).trans (congrArg
    (fun updated : State ctx Reference (model.HiddenState × History) =>
      updated.mapClassical (fun entry =>
        let next := record entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2))))) changed)

section Quantum

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {caller : RuntimeCtx .quantum}

/-- Compose the actual two records, transporting the second hypothesis on the genuine next Store. -/
lemma HasStoreUnitaryRecordOn.seq
    (first second : Circuit (.quantum gates oracles operations services)
      caller caller allowAllocation)
    (firstRecord : Store caller → Store caller × first.Path)
    (secondRecord : Store caller → Store caller × second.Path)
    (firstOperator secondOperator : Store caller → UnitaryOperator caller.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (allowed middle : Store caller → Prop)
    (firstEquation : HasStoreUnitaryRecordOn allowed first firstRecord firstOperator environment)
    (secondEquation : HasStoreUnitaryRecordOn middle second secondRecord secondOperator environment)
    (preserves : ∀ store, allowed store → middle (firstRecord store).1) :
    HasStoreUnitaryRecordOn allowed (first.seq second)
      (sequenceStoreRecord first second firstRecord secondRecord)
      (fun store => secondOperator (firstRecord store).1 * firstOperator store) environment := by
  intro Reference History historyFinite state supported
  have head := firstEquation Reference state supported
  have nextSupported := firstEquation.output_supported preserves Reference state supported
  have tail := secondEquation Reference (first.execute environment Reference state) nextSupported
  unfold ExecutesStoreUnitaryRecord at head tail ⊢
  rw [execute_seq, tail, head, ExecutionState.applyUnitary_mapClassical,
    ExecutionState.executionState_applyUnitary_comp]
  simp only [reference_product, State.mapHistory,
    ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end Quantum

end

end QuantumAlg.Circuit
