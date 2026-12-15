/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Offset
import all QuantumAlg.Components.Encoded.BitGates.Parallel
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-!
# Complete execution of the stored-word offset

The actual fixed comparisons compose to the original selected native gate list.
Every intermediate Store and selected path remains in the chronological record;
the identity on an arbitrary external Reference is preserved at every step.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime

noncomputable section

open Execution EncodedBit

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

private lemma native_nil_matrix (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : oracles.Interpretation) :
    (native physical sameWires []).matrix environment = 1 := by
  rw [native, unitaryOfEqualWires_matrix]
  exact UnitaryOperator.unitaryOperator_reindex_one _

private lemma native_append_matrix (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (first second : List (GateSpec encoding)) (environment : oracles.Interpretation) :
    (native physical sameWires (first ++ second)).matrix environment =
      (native physical sameWires second).matrix environment *
        (native physical sameWires first).matrix environment := by
  simp only [native, unitaryOfEqualWires_matrix,
    GateSpec.gateSpec_programList_append_matrix, UnitaryOperator.unitaryOperator_reindex_mul]

/-- Record every actual offset comparison on its predecessor's complete Store. -/
def offsetRecord (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    Store ctx → Store ctx × (offsetCode (oracles := oracles) (operations := operations)
      (services := services) layout physical sameWires source).Path :=
  Circuit.forRangeStoreRecord width (offsetBit layout physical sameWires source)
    (fun index => bitRecord physical sameWires source index [offsetGate layout index] [])

/-- The real complete offset has the original native matrix on every full input block. -/
lemma offsetCode_execute (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (offsetCode layout physical sameWires source).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((native physical sameWires (layout.offsetGates (storedWord source entry.1))).matrix
          environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let result := offsetRecord (oracles := oracles) (operations := operations)
              (services := services) layout physical sameWires source entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  let body := offsetBit (oracles := oracles) (operations := operations) (services := services)
    layout physical sameWires source
  let records := fun index => bitRecord (oracles := oracles) (operations := operations)
    (services := services) physical sameWires source index [offsetGate layout index] []
  let gates := fun (count : Nat) (indices : Fin count → Fin width) (store : Store ctx) =>
    (List.ofFn fun index => if (storedWord source store).getLsbD (indices index).val
      then [offsetGate layout (indices index)] else []).flatten
  have rangeEquation (count : Nat) (indices : Fin count → Fin width)
      (reference : Register) {history : Type} [Fintype history]
      (initial : State ctx reference (services.HiddenState × history)) :
      (Circuit.forRange count (fun index => body (indices index))).execute environment reference
          initial =
        (initial.applyUnitary fun entry => UnitaryOperator.prodTensor
          ((native physical sameWires (gates count indices entry.1)).matrix environment.quantum)
          (1 : UnitaryOperator reference)).mapClassical (fun entry =>
            let result := Circuit.forRangeStoreRecord count (fun index => body (indices index))
              (fun index => records (indices index)) entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
    induction count generalizing reference history with
    | zero =>
        have identityTensor : UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
            (1 : UnitaryOperator reference) = 1 := by
          apply Subtype.ext
          rw [unitaryOperator_prodTensor_identity]
          exact Matrix.one_kronecker_one
        have identityAction : (initial.applyUnitary fun _ =>
            UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register)
              (1 : UnitaryOperator reference)) = initial := by
          apply ExecutionState.ext
          intro entry
          simp only [ExecutionState.applyUnitary_block, identityTensor,
            DensityOperator.applyUnitary_one]
        simp only [gates, List.ofFn_zero, List.flatten_nil, native_nil_matrix, identityAction]
        exact (Circuit.execute_id_mapClassical (allowAllocation := false)
          (environment := environment) reference initial).trans
            (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)
    | succ count induction =>
        have composed := Circuit.execute_sequenceStoreUnitaryRecord
          (body (indices 0)) (Circuit.forRange count (fun index => body (indices index.succ)))
          (records (indices 0))
          (Circuit.forRangeStoreRecord count (fun index => body (indices index.succ))
            (fun index => records (indices index.succ)))
          (bitOperator physical sameWires source (indices 0) [offsetGate layout (indices 0)] []
            environment.quantum)
          (fun store => (native physical sameWires
            (gates count (fun index => indices index.succ) store)).matrix environment.quantum)
          environment
          (fun ref {_} _ part => offsetBit_execute layout physical sameWires source (indices 0)
            environment ref part)
          (fun ref {_} _ part => induction (fun index => indices index.succ) ref part)
          reference initial
        refine composed.trans ?_
        simp only [Circuit.forRangeStoreRecord, records, bitRecord,
          bitOperator, gates, List.ofFn_succ, List.flatten_cons, native_append_matrix]
        exact ExecutionState.executionState_mapClassical_congr_decision
          _ _ _ (fun _ => rfl) _ _
  refine (rangeEquation width id Reference state).trans ?_
  simp only [offsetRecord, body, records, gates, id_eq, Layout.offsetGates,
    offsetGate]
  exact ExecutionState.executionState_mapClassical_congr_decision
    _ _ _ (fun _ => rfl) _ _

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
