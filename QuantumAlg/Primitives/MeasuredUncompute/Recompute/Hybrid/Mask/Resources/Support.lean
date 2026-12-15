/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Mask
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources.Support

/-! # Complete actual mask feedback retains native and classical event support -/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask.OtherResources
noncomputable section
open Execution EncodedBit
variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {allowAllocation : Bool}
  (focus : Resource.Event (StoredBits.model services))
  (noGate : ∀ coordinate, focus ≠ .gate coordinate)
  (noClassical : ∀ coordinate, focus ≠ .classicalOperation coordinate)
  (physical : QubitLayout encoding.width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
include noGate noClassical

lemma phase_zero (word : EncodedBit.Word encoding width)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (path : (phaseCode (services := services) physical same word mask scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((phaseCode (services := services) physical same word mask scratch
      (allowAllocation := allowAllocation)).resourcePool path) = 0 :=
  StoredNative.NonNative.bits_count_zero focus noGate noClassical
    (StoredPhase.native physical same word) (StoredPhase.inputs mask) scratch path

private lemma flip_zero (control : EncodedBit encoding)
    (path : (flipCode (services := services) physical same control
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((flipCode (services := services) physical same control
      (allowAllocation := allowAllocation)).resourcePool path) = 0 :=
  StoredNative.NonNative.unitary_count_zero focus noGate noClassical _ path

lemma negative_zero (control : EncodedBit encoding) (word : EncodedBit.Word encoding width)
    (different : ∀ index, control.wire ≠ (word.bit index).wire)
    (mask : CInputRef ctx (.bits width)) (scratch : CWriteRef ctx .bit)
    (path : (negativeCode (services := services) physical same control word different mask scratch
      (allowAllocation := allowAllocation)).Path) :
    ResourcePool.count focus ((negativeCode (services := services) physical same control word
      different mask scratch (allowAllocation := allowAllocation)).resourcePool path) = 0 := by
  unfold negativeCode tailCode at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    flip_zero focus noGate noClassical, flip_zero focus noGate noClassical]
  have middle := StoredNative.NonNative.bits_count_zero focus noGate noClassical
    (StoredControlledPhase.native physical same control word different)
    (StoredPhase.inputs mask) scratch path.2.1
  change ResourcePool.count focus ((positiveCode (services := services) physical same word mask
    scratch control different (allowAllocation := allowAllocation)).resourcePool path.2.1) = 0
      at middle
  rw [middle, Nat.zero_add, Nat.add_zero]
end
end QuantumAlg.MeasuredUncompute.Recompute.Hybrid.Mask.OtherResources
