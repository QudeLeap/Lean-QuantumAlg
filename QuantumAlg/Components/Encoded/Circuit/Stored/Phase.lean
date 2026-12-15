/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.Gate.Unitary.Reindex

/-!
# Paid stored-mask phase correction with fixed one-bit native arms

The actual program stores one Z/identity pair for every public word position.
It copies each corresponding original mask bit into a real scratch before
selection, then clears scratch. The mathematical selected operator is exactly
the original physical Z word, with no whole-mask Circuit generator.
-/

namespace QuantumAlg.EncodedBit.StoredPhase

noncomputable section

open QuantumAlg Execution

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (word : EncodedBit.Word encoding width)
  (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)

/-- The same actual complete physical wires carry every fixed native phase gate. -/
def nativeAt (body : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires body

/-- The original stored mask supplies independently named source references. -/
def inputs (index : Fin width) : CInputRef ctx .bit := .bitsGet mask index

/-- This unitary is fixed before the corresponding stored bit is copied or selected. -/
def native (index : Fin width) :
    UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout :=
  nativeAt physical sameWires ((word.bit index).pauliZ physical .empty)

/-- The real paid schedule has only fixed Z/identity children. -/
def code : Circuit (StoredBits.model services) ctx ctx :=
  StoredBits.code (native physical sameWires word) (inputs mask) scratch

lemma inputs_read (index : Fin width) (store : Store ctx) :
    store.read (inputs mask index) = (store.read mask).bitGet index := rfl

private lemma nativeAt_identity_matrix (environment : OracleModel.empty.Interpretation) :
    (nativeAt physical sameWires
      (UnitaryCircuit.identity AlgorithmGate.model .empty physical.toQuantum)).matrix
        environment = 1 := by
  rw [nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.identity_matrix,
    UnitaryOperator.unitaryOperator_reindex_one]

private lemma nativeAt_seq_matrix
    (first second : UnitaryCircuit AlgorithmGate.model .empty physical.toQuantum)
    (environment : OracleModel.empty.Interpretation) :
    (nativeAt physical sameWires (first.seq second)).matrix environment =
      (nativeAt physical sameWires second).matrix environment *
        (nativeAt physical sameWires first).matrix environment := by
  simp only [nativeAt, unitaryOfEqualWires_matrix, UnitaryCircuit.seq_matrix,
    UnitaryOperator.unitaryOperator_reindex_mul]

/-- Interpret all fixed arms against the same original complete mask. -/
lemma originalSelected_matrix (positions : List (Fin width)) (store : Store ctx)
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.originalSelected (native physical sameWires word) (inputs mask)
      store positions).matrix environment =
      (nativeAt physical sameWires
        (Word.PhaseCorrection.sequence physical .empty word
          (positions.filter fun index => ((store.read mask).bitGet index).toBool))).matrix
            environment := by
  induction positions with
  | nil =>
      simp only [StoredBits.originalSelected, List.filter_nil,
        Word.PhaseCorrection.sequence, UnitaryCircuit.identity_matrix,
        nativeAt_identity_matrix]
  | cons position rest ih =>
      by_cases selected : ((store.read mask).bitGet position).toBool = true
      · simp only [StoredBits.originalSelected, inputs_read, selected, ite_true,
          List.filter_cons, Word.PhaseCorrection.sequence]
        rw [UnitaryCircuit.seq_matrix, ih, nativeAt_seq_matrix]
        rfl
      · have absent : ((store.read mask).bitGet position).toBool = false :=
          by cases value : ((store.read mask).bitGet position).toBool <;> simp_all
        simp only [StoredBits.originalSelected, inputs_read, absent, Bool.false_eq_true,
          ite_false, List.filter_cons,
          UnitaryCircuit.seq_matrix, UnitaryCircuit.identity_matrix, mul_one]
        exact ih

/-- The selected operator is the original physical phase program from the original mask. -/
lemma selected_matrix (store : Store ctx)
    (separate : ∀ index, scratch.key ∉ (inputs mask index).storageKeys)
    (environment : OracleModel.empty.Interpretation) :
    (StoredBits.selected (native physical sameWires word) (inputs mask) scratch store).matrix
        environment =
      (nativeAt physical sameWires (Word.PhaseCorrection.program physical .empty word
        (fun index => ((store.read mask).bitGet index).toBool))).matrix environment := by
  rw [StoredBits.selected_original _ _ _ _ separate]
  exact originalSelected_matrix physical sameWires word mask (List.finRange width)
    store environment

/-- Complete actual CQ paths retain the original mask operator and every old History entry. -/
lemma code_execute
    (separate : ∀ index, scratch.key ∉ (inputs mask index).storageKeys)
    (environment : (StoredBits.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (code physical sameWires word mask scratch).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((nativeAt physical sameWires
          (Word.PhaseCorrection.program physical .empty word
            (fun index => ((entry.1.read mask).bitGet index).toBool))).matrix
              environment.quantum) (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
                let result := StoredBits.record (native physical sameWires word)
                  (inputs mask) scratch entry.1
                (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
  change (StoredBits.code (native physical sameWires word) (inputs mask) scratch).execute
    environment Reference state = _
  rw [StoredBits.code_execute]
  simp_rw [selected_matrix physical sameWires word mask scratch _ separate environment.quantum]

/-- Every actual source copy and both actual clears are included in the same-run cost. -/
lemma code_classical_weight
    (path : (code (services := services) physical sameWires word mask scratch).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code physical sameWires word mask scratch).resourcePool path) = width + 2 :=
  StoredBits.code_classical_weight (native physical sameWires word) (inputs mask) scratch path

end

end QuantumAlg.EncodedBit.StoredPhase
