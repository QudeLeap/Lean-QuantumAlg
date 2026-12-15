/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources.Support
import all QuantumAlg.Core.Execution.Trace

/-! # Actual native transfer envelopes preserve every other event count -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Call.Control.OtherResources
noncomputable section
open Execution EncodedBit
variable {capacity : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (focus : Resource.Event (StoredBits.model services))
  (noGate : ∀ coordinate, focus ≠ .gate coordinate)
  (noClassical : ∀ coordinate, focus ≠ .classicalOperation coordinate)
  (placement : Placement capacity ctx)
include noGate noClassical

lemma native_zero (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (path : (native (services := services) (allowAllocation := allowAllocation)
      capacity placement program).Path) :
    ResourcePool.count focus ((native (services := services) (allowAllocation := allowAllocation)
      capacity placement program).resourcePool path) = 0 :=
  StoredNative.NonNative.unitary_count_zero focus noGate noClassical _ path

lemma code_count (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (path : (code capacity stream width bounded placement mode body).Path) :
    ResourcePool.count focus ((code capacity stream width bounded placement mode body).resourcePool
      path) = ResourcePool.count focus (body.resourcePool path.2.1) := by
  unfold code at path ⊢
  rw [Circuit.resourcePool_count_seq, Circuit.resourcePool_count_seq,
    native_zero focus noGate noClassical, native_zero focus noGate noClassical,
    Nat.zero_add, Nat.add_zero]
end
end Call.Control.OtherResources

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
