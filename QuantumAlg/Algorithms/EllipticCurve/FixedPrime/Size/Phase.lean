/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Code

/-! # Static nodes of the existing complete stored-mask schedules -/

namespace QuantumAlg.EncodedBit.StoredBits

open Execution

private lemma bit_code_size {n : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (position : Fin n) (allocation : Bool) :
    (bitCode (services := services) native input scratch position allocation).size =
      6 + (native position).size := by
  simp only [bitCode, BitWord.instruction, Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    Circuit.circuit_classical_size, Circuit.circuit_unitary_size]
  change 1 + 1 + (1 + (1 + (native position).size) + 2) = 6 + (native position).size
  omega

private lemma load_code_constant_arm_size {n : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (allocation : Bool) (arm : Nat) (sizes : ∀ position, (native position).size = arm)
    (positions : List (Fin n)) :
    (loadCode (services := services) native input scratch positions allocation).size =
      2 + positions.length * (7 + arm) := by
  induction positions with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
    rfl
  | cons position rest ih =>
    simp only [loadCode, Circuit.circuit_seq_size, bit_code_size, sizes, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    omega

private lemma code_constant_arm_size {n : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (allocation : Bool) (arm : Nat) (sizes : ∀ position, (native position).size = arm) :
    (code (services := services) native input scratch allocation).size =
      6 + n * (7 + arm) := by
  simp only [code, BitWord.instruction, Circuit.circuit_seq_size, Circuit.circuit_classical_size,
    load_code_constant_arm_size native input scratch allocation arm sizes, List.length_finRange]
  omega

end QuantumAlg.EncodedBit.StoredBits

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid

open Execution EncodedBit

private lemma measured_mask_phase_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width) (mask : CInputRef ctx (.bits width))
    (scratch : CWriteRef ctx .bit) (allocation : Bool) :
    (Mask.phaseCode (services := services) physical sameWires word mask scratch allocation).size =
      6 + 9 * width := by
  have sizes (index : Fin width) : (StoredPhase.native physical sameWires word index).size = 2 :=
    rfl
  rw [Mask.phaseCode, StoredBits.code_constant_arm_size _ _ _ allocation 2 sizes]
  omega

private lemma measured_mask_negative_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit) (allocation : Bool) :
    (Mask.negativeCode (services := services) physical sameWires control word different
      mask scratch allocation).size = 14 + 13 * width := by
  have sizes (index : Fin width) :
      (StoredControlledPhase.native physical sameWires control word different index).size = 6 :=
    rfl
  have flip : (Mask.flipCode (services := services) physical sameWires control allocation).size =
      3 := rfl
  simp only [Mask.negativeCode, Mask.tailCode, Mask.positiveCode, Circuit.circuit_seq_size, flip,
    StoredBits.code_constant_arm_size _ _ _ allocation 6 sizes]
  omega

private lemma measured_hybrid_static_size {Data : Type} {encoding : BinaryLabelEncoding Data}
    {width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allocation : Bool}
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (computed : EncodedBit.Word encoding width) (control : EncodedBit encoding)
    (saved : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (saved.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (forward reverse : Circuit (StoredBits.model services) ctx ctx allocation) :
    (code physical sameWires computed control saved different mask scratch forward reverse).size =
      23 + 22 * width + forward.size + reverse.size := by
  simp only [code, first, last, Circuit.circuit_seq_size, measured_mask_phase_size,
    measured_mask_negative_size]
  omega

end QuantumAlg.MeasuredUncompute.Recompute.Hybrid
