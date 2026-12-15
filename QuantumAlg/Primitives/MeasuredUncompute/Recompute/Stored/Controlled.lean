/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Phase
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Controlled

/-!
# Paid stored-mask correction in the coherent zero-control sector

The original quantum control is flipped before and after the complete fixed
H-CNOT-H schedule. Actual classical copies select its stored one-bit arms.
The control is never measured, and the complete physical word supplies the
same relative character in both coherent sectors.
-/

namespace QuantumAlg.MeasuredUncompute.StoredControlledPhase

noncomputable section

open QuantumAlg Execution EncodedBit

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (word.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- Every fixed arm is the original coherent H-CNOT-H instruction. -/
def native (index : Fin width) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  StoredPhase.nativeAt physical sameWires
    (control.controlledZ physical .empty (word.bit index) (different index))

/-- The public position list stores all arms before any source bit is read. -/
def positiveCode : Circuit (StoredBits.model services) ctx ctx :=
  StoredBits.code (native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch

/-- The quantum control flip is a genuine one-qubit native instruction. -/
def flipCode : Circuit (StoredBits.model services) ctx ctx :=
  .unitary (StoredPhase.nativeAt physical sameWires ((GateSpec.x control).program physical .empty))

/-- The paid positive schedule is followed by the original control-restoring X. -/
def tailCode : Circuit (StoredBits.model services) ctx ctx :=
  .seq (positiveCode physical sameWires control word different mask scratch)
    (flipCode physical sameWires control)

/-- Both literal control flips enclose the complete paid feedback. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  .seq (flipCode physical sameWires control)
    (tailCode physical sameWires control word different mask scratch)

/-- The actual positive schedule retains every paid copy, chosen arm and clear. -/
def positiveRecord (store : Store ctx) : Store ctx ×
    (positiveCode (services := services) physical sameWires control word different
      mask scratch).Path :=
  StoredBits.record (native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch store

/-- The actual tail retains the restoring flip beside the full paid path. -/
def tailRecord (store : Store ctx) : Store ctx ×
    (tailCode (services := services) physical sameWires control word different
      mask scratch).Path :=
  let middle := positiveRecord physical sameWires control word different mask scratch store
  (middle.1, (middle.2, ()))

/-- The actual complete record also retains both quantum flip paths. -/
def record (store : Store ctx) : Store ctx ×
    (code (services := services) physical sameWires control word different mask scratch).Path :=
  let result := tailRecord physical sameWires control word different mask scratch store
  (result.1, ((), result.2))

private lemma nativeAt_identity_matrix (environment : OracleModel.empty.Interpretation) :
    (StoredPhase.nativeAt physical sameWires
      (UnitaryCircuit.identity AlgorithmGate.model .empty physical.toQuantum)).matrix
        environment = 1 := by
  rw [StoredPhase.nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.identity_matrix,
    UnitaryOperator.unitaryOperator_reindex_one]

private lemma nativeAt_seq_matrix
    (first second : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (StoredPhase.nativeAt physical sameWires (first.seq second)).matrix environment =
      (StoredPhase.nativeAt physical sameWires second).matrix environment *
        (StoredPhase.nativeAt physical sameWires first).matrix environment := by
  simp only [StoredPhase.nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- Interpret fixed selected arms using the original complete mask. -/
lemma originalSelected_matrix (positions : List (Fin width)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.originalSelected (native physical sameWires control word different)
      (StoredPhase.inputs mask) store positions).matrix environment =
      (StoredPhase.nativeAt physical sameWires
        (Word.PhaseCorrection.Controlled.positiveSequence physical .empty control word different
          (positions.filter fun index => ((store.read mask).bitGet index).toBool))).matrix
            environment := by
  induction positions with
  | nil =>
      simp only [StoredBits.originalSelected, List.filter_nil,
        Word.PhaseCorrection.Controlled.positiveSequence, UnitaryCircuit.identity_matrix,
        nativeAt_identity_matrix]
  | cons position rest ih =>
      by_cases selected : ((store.read mask).bitGet position).toBool = true
      · simp only [StoredBits.originalSelected, StoredPhase.inputs_read, selected, ite_true,
          List.filter_cons, Word.PhaseCorrection.Controlled.positiveSequence]
        rw [UnitaryCircuit.seq_matrix, ih, nativeAt_seq_matrix]
        rfl
      · have absent : ((store.read mask).bitGet position).toBool = false :=
          by cases value : ((store.read mask).bitGet position).toBool <;> simp_all
        simp only [StoredBits.originalSelected, StoredPhase.inputs_read, absent,
          Bool.false_eq_true, ite_false, List.filter_cons, UnitaryCircuit.seq_matrix,
          UnitaryCircuit.identity_matrix, mul_one]
        exact ih

private lemma selected_matrix (store : Store ctx)
    (separate : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.selected (native physical sameWires control word different)
      (StoredPhase.inputs mask) scratch store).matrix environment =
      (StoredPhase.nativeAt physical sameWires
        (Word.PhaseCorrection.Controlled.positiveSequence physical .empty control word different
          (Word.PhaseCorrection.selected
            (fun index => ((store.read mask).bitGet index).toBool)))).matrix environment := by
  rw [StoredBits.selected_original _ _ _ _ separate]
  exact originalSelected_matrix physical sameWires control word different mask
    (List.finRange width) store environment

/-- The paid positive schedule preserves complete CQ and arbitrary external correlations. -/
lemma positiveCode_execute
    (separate : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (positiveCode physical sameWires control word different mask scratch).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires
          (Word.PhaseCorrection.Controlled.positiveSequence physical .empty control word different
            (Word.PhaseCorrection.selected
              (fun index => ((entry.1.read mask).bitGet index).toBool)))).matrix
                environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                  let result := positiveRecord physical sameWires control word different
                    mask scratch entry.1
                  (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  change (StoredBits.code (native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch).execute environment Reference state = _
  rw [StoredBits.code_execute]
  simp_rw [selected_matrix physical sameWires control word different mask scratch _
    separate environment.quantum]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma flipCode_execute
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (flipCode physical sameWires control).execute environment Reference state =
      (state.applyUnitary fun _ => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires
          ((GateSpec.x control).program physical .empty)).matrix environment.quantum)
            (1 : UnitaryOperator Reference)).mapClassical
              (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) := by
  exact (Circuit.execute_unitary environment state
    (StoredPhase.nativeAt physical sameWires
      ((GateSpec.x control).program physical .empty))).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)

private lemma tailCode_execute
    (separate : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (tailCode physical sameWires control word different mask scratch).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (((StoredPhase.nativeAt physical sameWires
          ((GateSpec.x control).program physical .empty)).matrix environment.quantum) *
            ((StoredPhase.nativeAt physical sameWires
              (Word.PhaseCorrection.Controlled.positiveSequence physical .empty
                control word different (Word.PhaseCorrection.selected
                  (fun index => ((entry.1.read mask).bitGet index).toBool)))).matrix
                    environment.quantum)) (1 : UnitaryOperator Reference)).mapClassical
                      (fun entry =>
                        let result := tailRecord physical sameWires control word different
                          mask scratch entry.1
                        (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services)
    (positiveCode physical sameWires control word different mask scratch)
    (flipCode physical sameWires control)
    (positiveRecord physical sameWires control word different mask scratch)
    (fun store => (store, ()))
    (fun store => (StoredPhase.nativeAt physical sameWires
      (Word.PhaseCorrection.Controlled.positiveSequence physical .empty control word different
        (Word.PhaseCorrection.selected
          (fun index => ((store.read mask).bitGet index).toBool)))).matrix environment.quantum)
    (fun _ => (StoredPhase.nativeAt physical sameWires
      ((GateSpec.x control).program physical .empty)).matrix environment.quantum)
    environment
    (fun reference _ _ initial => positiveCode_execute physical sameWires control word different
      mask scratch separate environment reference initial)
    (fun reference _ _ initial => by
      exact (flipCode_execute physical sameWires control environment reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl))
    Reference state
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Both coherent sectors receive exactly the original full-mask negative-control operator. -/
lemma code_execute
    (separate : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires control word different mask scratch).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires
          (Word.PhaseCorrection.Controlled.program physical .empty control word different false
            (fun index => ((entry.1.read mask).bitGet index).toBool))).matrix
              environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                let result := record physical sameWires control word different mask scratch entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services)
    (flipCode physical sameWires control)
    (tailCode physical sameWires control word different mask scratch)
    (fun store => (store, ()))
    (tailRecord physical sameWires control word different mask scratch)
    (fun _ => (StoredPhase.nativeAt physical sameWires
      ((GateSpec.x control).program physical .empty)).matrix environment.quantum)
    (fun store => (StoredPhase.nativeAt physical sameWires
      ((GateSpec.x control).program physical .empty)).matrix environment.quantum *
        (StoredPhase.nativeAt physical sameWires
          (Word.PhaseCorrection.Controlled.positiveSequence physical .empty control word different
            (Word.PhaseCorrection.selected
              (fun index => ((store.read mask).bitGet index).toBool)))).matrix environment.quantum)
    environment
    (fun reference _ _ initial => by
      exact (flipCode_execute physical sameWires control environment reference initial).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl))
    (fun reference _ _ initial => tailCode_execute physical sameWires control word different
      mask scratch separate environment reference initial)
    Reference state
  simp only [Word.PhaseCorrection.Controlled.program, Word.PhaseCorrection.Controlled.sequence,
    Bool.false_eq_true, ite_false, nativeAt_seq_matrix, mul_assoc] at actual ⊢
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The same real scratch is cleared before the final quantum control flip. -/
lemma record_scratch_zero (store : Store ctx) :
    ((record (services := services) physical sameWires control word different
      mask scratch store).1.read (.storage scratch.toCStorageRef)).toBool = false :=
  StoredBits.record_scratch_zero (native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch store

/-- The entire sequence retains each separate structural caller-store reference. -/
lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (record (services := services) physical sameWires control word different mask scratch
      store).1.read observed = store.read observed :=
  StoredBits.record_other (native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch store observed separate

/-- The same paid positive path has one actual copy per position and two actual clears. -/
lemma positiveCode_classical_weight
    (path : (positiveCode (services := services) physical sameWires control word different
      mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((positiveCode physical sameWires control word different mask scratch).resourcePool path) =
        width + 2 :=
  StoredBits.code_classical_weight (native physical sameWires control word different)
    (StoredPhase.inputs mask) scratch path

end

end QuantumAlg.MeasuredUncompute.StoredControlledPhase
