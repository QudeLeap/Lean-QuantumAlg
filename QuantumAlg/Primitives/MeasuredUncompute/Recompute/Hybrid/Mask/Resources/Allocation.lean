/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits.Resources.Allocation
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Stored.Controlled
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources

/-! # Complete paid full-mask bounds for either actual allocation permission -/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask.Allocation
noncomputable section
open Execution EncodedBit
variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (physical : QubitLayout encoding.width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)

lemma phase_classical_weight (word : EncodedBit.Word encoding width)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (path : (phaseCode (services := services) physical same word mask scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((phaseCode (services := services) physical same word mask scratch
        (allowAllocation := allowAllocation)).resourcePool path) = width + 2 :=
  StoredBits.Allocation.code_classical_weight (StoredPhase.native physical same word)
    (StoredPhase.inputs mask) scratch path

lemma negative_classical_weight (control : EncodedBit encoding)
    (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (path : (negativeCode (services := services) physical same control word different
      mask scratch (allowAllocation := allowAllocation)).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((negativeCode (services := services) physical same control word different
        mask scratch (allowAllocation := allowAllocation)).resourcePool path) = width + 2 := by
  unfold negativeCode tailCode at path ⊢
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq]
  simp only [flipCode, StoredWordInput.pure_classical_weight, Nat.zero_add, Nat.add_zero]
  exact StoredBits.Allocation.code_classical_weight
    (StoredControlledPhase.native physical same control word different)
    (StoredPhase.inputs mask) scratch path.2.1

lemma phase_quantumTime_le (word : EncodedBit.Word encoding width)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (path : (phaseCode (services := services) physical same word mask scratch
      (allowAllocation := allowAllocation)).Path) :
    (phaseCode (services := services) physical same word mask scratch
      (allowAllocation := allowAllocation)).quantumTime path ≤ width := by
  have actual := StoredBits.Allocation.code_quantumTime_le
    (StoredPhase.native physical same word) (StoredPhase.inputs mask) scratch 1
    (fun _ => by rfl) path
  exact actual.trans_eq (Nat.mul_one _)

private lemma flip_quantumTime_le (control : EncodedBit encoding)
    (path : (flipCode (services := services) physical same control
      (allowAllocation := allowAllocation)).Path) :
    (flipCode (services := services) physical same control
      (allowAllocation := allowAllocation)).quantumTime path ≤ 1 := by
  have actual := StoredBits.Allocation.native_quantumTime_le (ctx := ctx) (services := services)
    (allowAllocation := allowAllocation)
    (StoredPhase.nativeAt physical same ((GateSpec.x control).program physical .empty)) path
  exact actual.trans_eq (by rfl)

lemma negative_quantumTime_le (control : EncodedBit encoding)
    (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (path : (negativeCode (services := services) physical same control word different
      mask scratch (allowAllocation := allowAllocation)).Path) :
    (negativeCode (services := services) physical same control word different
      mask scratch (allowAllocation := allowAllocation)).quantumTime path ≤ 3 * width + 2 := by
  unfold negativeCode tailCode at path ⊢
  rcases path with ⟨first, middle, last⟩
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_seq]
  have f := flip_quantumTime_le physical same control first
  have l := flip_quantumTime_le physical same control last
  have m := StoredBits.Allocation.code_quantumTime_le
    (StoredControlledPhase.native physical same control word different)
    (StoredPhase.inputs mask) scratch 3 (fun _ => by rfl) middle
  change (positiveCode (services := services) physical same word mask scratch control different
    (allowAllocation := allowAllocation)).quantumTime middle ≤ width * 3 at m
  omega
end
end QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask.Allocation
