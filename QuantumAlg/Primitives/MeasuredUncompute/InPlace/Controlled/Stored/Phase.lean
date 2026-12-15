/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Small.Phase
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Controlled
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Stored
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Layout
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Native
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.Native.Frame.Controlled

/-! # Read the original measured result through fixed controlled phase arms -/

namespace QuantumAlg.MeasuredUncompute.InPlaceControlled

noncomputable section

open Execution EncodedBit
open MAU.Inversion.SharedEEA

namespace StoredPhase

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable (width : Nat) (word : EncodedBit.Word (NativeFrameControl.encoding width) width)
  (different : ∀ index, (NativeFrameControl.control width).wire ≠ (word.bit index).wire)

private def nativeStep (index : Fin width) : NativeCircuit width :=
  (NativeFrameControl.control width).controlledZ (nativeLayout width) .empty
    (word.bit index) (different index)

private lemma placement_sequence (first second : NativeCircuit width)
    (environment : OracleModel.empty.Interpretation) :
    (runtimeProgram width (first.seq second)).matrix environment =
      (runtimeProgram width second).matrix environment *
        (runtimeProgram width first).matrix environment := by
  simp only [runtimeProgram, UnitaryCircuit.placeAt_matrix, UnitaryCircuit.seq_matrix,
    UnitaryCircuit.operatorAt, UnitaryOperator.unitaryOperator_reindex_mul,
    QuantumLayout.Embedding.embedding_lift_mul]

private lemma placement_empty (environment : OracleModel.empty.Interpretation) :
    (runtimeProgram width
      (.identity AlgorithmGate.model .empty (nativeLayout width).toQuantum)).matrix environment =
      1 := by
  simp only [runtimeProgram, UnitaryCircuit.placeAt_matrix, UnitaryCircuit.identity_matrix,
    UnitaryCircuit.operatorAt, UnitaryOperator.unitaryOperator_reindex_one,
    QuantumLayout.Embedding.embedding_liftOperator_one]

/-- Each concrete result cell chooses one fixed actual H–CNOT–H arm or identity. -/
def code (allowAllocation : Bool := true) :
    Circuit (.quantum AlgorithmGate.model .empty) (context width) (context width)
      allowAllocation :=
  Word.PhaseCorrection.Stored.code (resultInput width)
    (fun index => runtimeProgram width (nativeStep width word different index))
    (List.finRange width)

private lemma selected_operator (bits : Fin width → Bool) (positions : List (Fin width))
    (environment : OracleModel.empty.Interpretation) :
    (Word.PhaseCorrection.Stored.selected
      (fun index => runtimeProgram width (nativeStep width word different index))
      bits positions).matrix environment =
    (runtimeProgram width (Word.PhaseCorrection.Controlled.positiveSequence (nativeLayout width)
      .empty (NativeFrameControl.control width) word different
        (positions.filter bits))).matrix environment := by
  induction positions with
  | nil =>
      simpa only [Word.PhaseCorrection.Stored.selected,
        List.filter_nil, Word.PhaseCorrection.Controlled.positiveSequence,
        UnitaryCircuit.identity_matrix]
        using (placement_empty width environment).symm
  | cons index rest ih =>
      cases active : bits index
      · simpa [Word.PhaseCorrection.Stored.selected, active] using ih
      · simp only [Word.PhaseCorrection.Stored.selected, ite_eq_left active,
          List.filter_cons_of_pos active, Word.PhaseCorrection.Controlled.positiveSequence,
          UnitaryCircuit.seq_matrix]
        rw [ih]
        exact (placement_sequence width (nativeStep width word different index)
          (Word.PhaseCorrection.Controlled.positiveSequence (nativeLayout width) .empty
            (NativeFrameControl.control width) word different (rest.filter bits))
          environment).symm

/-- Retain the true read at every original position alongside the untouched Store. -/
def record (store : Store (context width)) (allowAllocation : Bool := true) :
    (code width word different allowAllocation).Path :=
  Word.PhaseCorrection.Stored.record (resultInput width)
    (fun index => runtimeProgram width (nativeStep width word different index))
    (List.finRange width) store

/-- Equality on every input Store and Reference block uses the original sparse native word. -/
lemma execute_code
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context width) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (allowAllocation : Bool := true) :
    (code width word different allowAllocation).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((runtimeProgram width (Word.PhaseCorrection.Controlled.program (nativeLayout width)
          .empty (NativeFrameControl.control width) word different true
            (QubitReadouts.mask (entry.1.read (resultInput width))))).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          record width word different entry.1 allowAllocation)))) := by
  have actual := Word.PhaseCorrection.Stored.code_realizes (allowAllocation := allowAllocation)
    (resultInput width)
    (fun index => runtimeProgram width (nativeStep width word different index))
    (List.finRange width) environment Reference state
  refine actual.trans ?_
  have operators := funext fun entry : Store (context width) ×
      (ClassicalOracleModel.empty.HiddenState × History) =>
    congrArg (fun operator => UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
      (selected_operator width word different
        (QubitReadouts.mask (entry.1.read (resultInput width))) (List.finRange width)
        environment.quantum)
  change (_ : State (context width) Reference _) = _
  rw [operators]
  rfl


private abbrev Model := ExecutionModel.quantum AlgorithmGate.model .empty

private def controlFlip (width : Nat) : NativeCircuit width :=
  (GateSpec.x (NativeFrameControl.control width)).program (nativeLayout width) .empty

/-- The zero-controlled word keeps both original physical X gates. -/
def zeroCode (allowAllocation : Bool := true) :
    Circuit Model (context width) (context width) allowAllocation :=
  let flip := nativeCode width (controlFlip width) allowAllocation
  (flip.seq (code width word different allowAllocation)).seq flip

/-- In the zero-controlled word the two fixed X gates have their own path positions. -/
def zeroRecord (store : Store (context width)) (allowAllocation : Bool := true) :
    (zeroCode width word different allowAllocation).Path :=
  (((), record width word different store allowAllocation), ())

/-- The negative coherent control has the same full original operation and actual result reads. -/
lemma execute_zeroCode (environment : Model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context width) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (allowAllocation : Bool := true) :
    (zeroCode width word different allowAllocation).execute environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((runtimeProgram width (Word.PhaseCorrection.Controlled.program (nativeLayout width)
          .empty (NativeFrameControl.control width) word different false
            (QubitReadouts.mask (entry.1.read (resultInput width))))).matrix environment.quantum)
        (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1, (entry.2.2,
          zeroRecord width word different entry.1 allowAllocation)))) := by
  let flip := nativeCode width (controlFlip width) allowAllocation
  let middle := code width word different allowAllocation
  let flipRecord (store : Store (context width)) : Store (context width) × flip.Path :=
    (store, ())
  let middleRecord (store : Store (context width)) : Store (context width) × middle.Path :=
    (store, record width word different store allowAllocation)
  let flipOp := (runtimeProgram width (controlFlip width)).matrix environment.quantum
  let nativePositive (store : Store (context width)) := Word.PhaseCorrection.Controlled.program
    (nativeLayout width) .empty (NativeFrameControl.control width) word different true
    (QubitReadouts.mask (store.read (resultInput width)))
  let middleOp := fun store => (runtimeProgram width (nativePositive store)).matrix
    environment.quantum
  have flipActual (reference : Register) {history : Type} [Fintype history]
      (input : State (context width) reference (ClassicalOracleModel.empty.HiddenState × history)) :
      flip.execute environment reference input =
        (input.applyUnitary fun _ => UnitaryOperator.prodTensor flipOp
          (1 : UnitaryOperator reference)).mapClassical
          (fun entry =>
            let result := flipRecord entry.1
            (result.1, (entry.2.1, (entry.2.2, result.2)))) := by
    exact (Circuit.execute_unitary environment input (runtimeProgram width
      (controlFlip width))).trans
      (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)
  have head := Circuit.execute_sequenceStoreUnitaryRecord flip middle flipRecord middleRecord
    (fun _ => flipOp) middleOp environment
    (by
      intro reference history _ input
      exact (flipActual reference input).trans
        (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _))
    (by
      intro reference history _ input
      exact (execute_code width word different environment reference input allowAllocation).trans
        (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _))
  have actual := Circuit.execute_sequenceStoreUnitaryRecord (flip.seq middle) flip
    (Circuit.sequenceStoreRecord flip middle flipRecord middleRecord) flipRecord
    (fun store => middleOp store * flipOp) (fun _ => flipOp) environment head
    (by
      intro reference history _ input
      exact (flipActual reference input).trans
        (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _))
    Reference state
  refine actual.trans ?_
  have sameOp (store : Store (context width)) :
      flipOp * (middleOp store * flipOp) =
        (runtimeProgram width (Word.PhaseCorrection.Controlled.program (nativeLayout width)
          .empty (NativeFrameControl.control width) word different false
            (QubitReadouts.mask (store.read (resultInput width))))).matrix environment.quantum := by
    change flipOp * (middleOp store * flipOp) =
      (runtimeProgram width (((controlFlip width).seq (nativePositive store)).seq
        (controlFlip width))).matrix environment.quantum
    rw [placement_sequence width, placement_sequence width]
  have operators := funext fun entry : Store (context width) ×
      (ClassicalOracleModel.empty.HiddenState × History) =>
    congrArg (fun operator => UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
      (sameOp entry.1)
  change (_ : State (context width) Reference _) = _
  rw [operators]
  rfl

end StoredPhase

end

end QuantumAlg.MeasuredUncompute.InPlaceControlled
