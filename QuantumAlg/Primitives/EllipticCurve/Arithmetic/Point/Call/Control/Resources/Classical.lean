/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources

/-! # Actual native transfers retain the complete consuming classical cost -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
noncomputable section
open Execution EncodedBit
variable (capacity : Nat) {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {allowAllocation : Bool} (placement : Placement capacity ctx)

lemma native_classical_weight (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (path : (native (services := services) (allowAllocation := allowAllocation)
      capacity placement program).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((native (services := services) (allowAllocation := allowAllocation)
        capacity placement program).resourcePool path) = 0 :=
  StoredWordInput.pure_classical_weight (placed capacity placement program) path

lemma code_classical_weight (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) (mode : Mode)
    (body : Circuit (model services) ctx ctx allowAllocation)
    (path : (code capacity stream width bounded placement mode body).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((code capacity stream width bounded placement mode body).resourcePool path) =
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (body.resourcePool path.2.1) := by
  unfold code at path ⊢
  rw [StoredWordInput.classicalWeight_seq, StoredWordInput.classicalWeight_seq,
    native_classical_weight, native_classical_weight, Nat.zero_add, Nat.add_zero]
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Control
