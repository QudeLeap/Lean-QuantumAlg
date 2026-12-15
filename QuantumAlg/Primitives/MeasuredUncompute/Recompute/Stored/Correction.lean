/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled

/-!
# The same actual stored mask controls recomputation and the inactive correction

Both feedback schedules contain only fixed native arms and real classical
copies. The second schedule reads the complete mask retained by the first;
the two chronological paths, scratch clears and external correlations remain.
The arithmetic caller must separately prove the computed-word character.
-/

namespace QuantumAlg.MeasuredUncompute.StoredCorrection

noncomputable section

open QuantumAlg Execution EncodedBit

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (compute : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
  (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
  (saved : EncodedBit.Word encoding width)
  (different : ∀ index, control.wire ≠ (saved.bit index).wire)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- The literal recompute/phase/inverse schedule precedes the full inactive correction. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  .seq (StoredRecompute.code physical sameWires compute computed mask scratch)
    (StoredControlledPhase.code physical sameWires control saved different mask scratch)

/-- Both actual schedules retain their ordered paths and real intermediate Store. -/
def record (store : Store ctx) : Store ctx ×
    (code (services := services) physical sameWires compute computed control saved different
      mask scratch).Path :=
  Circuit.sequenceStoreRecord
    (StoredRecompute.code physical sameWires compute computed mask scratch)
    (StoredControlledPhase.code physical sameWires control saved different mask scratch)
    (StoredRecompute.record physical sameWires compute computed mask scratch)
    (StoredControlledPhase.record physical sameWires control saved different mask scratch) store

private lemma nativeAt_seq_matrix
    (first second : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (StoredPhase.nativeAt physical sameWires (first.seq second)).matrix environment =
      (StoredPhase.nativeAt physical sameWires second).matrix environment *
        (StoredPhase.nativeAt physical sameWires first).matrix environment := by
  simp only [StoredPhase.nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- Actual full-CQ feedback uses one original complete mask in both coherent sectors. -/
lemma code_execute (separate : scratch.key ∉ mask.storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires compute computed control saved different mask scratch).execute
      environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((StoredPhase.nativeAt physical sameWires
          ((Recompute.program physical compute computed
            (fun index => ((entry.1.read mask).bitGet index).toBool)).seq
              (Word.PhaseCorrection.Controlled.program physical .empty control saved different
                false (fun index => ((entry.1.read mask).bitGet index).toBool)))).matrix
                  environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                    let result := record physical sameWires compute computed control saved
                      different mask scratch entry.1
                    (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  have individual : ∀ index, scratch.key ∉ (StoredPhase.inputs mask index).storageKeys :=
    fun _ => separate
  have actual := Circuit.execute_sequenceStoreUnitaryRecord
    (gates := AlgorithmGate.model) (oracles := OracleModel.empty)
    (operations := BitWord.model) (services := services)
    (StoredRecompute.code physical sameWires compute computed mask scratch)
    (StoredControlledPhase.code physical sameWires control saved different mask scratch)
    (StoredRecompute.record physical sameWires compute computed mask scratch)
    (StoredControlledPhase.record physical sameWires control saved different mask scratch)
    (fun store => (StoredPhase.nativeAt physical sameWires
      (Recompute.program physical compute computed
        (fun index => ((store.read mask).bitGet index).toBool))).matrix environment.quantum)
    (fun store => (StoredPhase.nativeAt physical sameWires
      (Word.PhaseCorrection.Controlled.program physical .empty control saved different false
        (fun index => ((store.read mask).bitGet index).toBool))).matrix environment.quantum)
    environment
    (fun reference _ _ initial => StoredRecompute.code_execute physical sameWires compute
      computed mask scratch individual environment reference initial)
    (fun reference _ _ initial => StoredControlledPhase.code_execute physical sameWires control
      saved different mask scratch individual environment reference initial)
    Reference state
  simp only [nativeAt_seq_matrix] at actual ⊢
  simp_rw [StoredRecompute.record_other physical sameWires compute computed mask scratch
    _ mask separate] at actual
  refine actual.trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The complete mask and every other structural read outside scratch survive both schedules. -/
lemma record_other (store : Store ctx) {shape : CShape} (observed : CInputRef ctx shape)
    (separate : scratch.key ∉ observed.storageKeys) :
    (record (services := services) physical sameWires compute computed control saved different
      mask scratch store).1.read observed = store.read observed := by
  exact (StoredControlledPhase.record_other physical sameWires control saved different mask
    scratch _ observed separate).trans
      (StoredRecompute.record_other physical sameWires compute computed mask scratch store
        observed separate)

/-- The same real scratch is zero after both paid cleanup operations. -/
lemma record_scratch_zero (store : Store ctx) :
    ((record (services := services) physical sameWires compute computed control saved different
      mask scratch store).1.read (.storage scratch.toCStorageRef)).toBool = false :=
  StoredControlledPhase.record_scratch_zero physical sameWires control saved different mask
    scratch _

end

end QuantumAlg.MeasuredUncompute.StoredCorrection
