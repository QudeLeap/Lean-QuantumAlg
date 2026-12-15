/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Direct.Owned
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources.Support

/-! # Exact full-width measurements of the actual direct reset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Reset.Storage.ResultFrame
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup Gate.ClassicalMask
variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {width : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  (focus : Resource.Event (StoredBits.model services))
  (noGate : ∀ coordinate, focus ≠ .gate coordinate)
  (noClassical : ∀ coordinate, focus ≠ .classicalOperation coordinate)
include noGate noClassical

lemma directReset_other_count (frame : ResultFrame ctx width) (owned : OwnedTarget ctx width)
    (physical : QubitLayout encoding.width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding width)
    (distinct : Function.Injective fun index => (word.bit index).wire)
    (path : (frame.directReset (oracles := .empty) (services := services)
      owned physical same word distinct).Path) :
    ResourcePool.count focus ((frame.directReset (oracles := .empty) (services := services)
      owned physical same word distinct).resourcePool path) =
      if Resource.Event.measurement (model := StoredBits.model services) (2 : ℕ+) = focus
        then width else 0 := by
  classical
  unfold directReset at path ⊢
  rcases path with ⟨head, measured, packed, corrected⟩
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    Circuit.resourcePool_count_seq, StoredNative.NonNative.unitary_count_zero
      focus noGate noClassical]
  have packedZero : ResourcePool.count focus
      ((MaskParity.instruction (oracles := .empty) (services := services)
        (resultPackOp frame.output frame.mask)).resourcePool packed) = 0 := by
    change ResourcePool.count focus (ResourcePool.singleton (.classicalOperation _)) = 0
    exact ResourcePool.count_singleton_of_ne (noClassical _) 1
  obtain ⟨selected, _, pool⟩ := frame.correction_resourcePool owned
    .empty BitWord.model services corrected
  rw [packedZero, pool, ResourcePool.count_nsmul,
    ResourcePool.count_singleton_of_ne (noGate .singleQubit), Nat.mul_zero,
    Nat.zero_add, Nat.add_zero]
  rw [Circuit.measurementSequence_qubit_resourcePool _ (by
    intro item member
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
    exact resultWire_qubit physical same (word.bit index))]
  rw [ResourcePool.count_nsmul, ResourcePool.count_singleton]
  split <;> simp_all [Circuit.zEvent, resultReadouts]
end
end Reset.Storage.ResultFrame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
