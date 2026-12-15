/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Resources.Classical
import all QuantumAlg.Components.Encoded.Circuit.Stored.Word.Resources

/-! # Actual fixed Sparse Call classical work retains every full mask instruction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Parameters.ClassicalResources
noncomputable section
open Execution EncodedBit
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} (physical : Parameters params capacity ctx)

lemma native_classical_zero (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (path : (physical.native (services := services) program).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((physical.native (services := services) program).resourcePool path) = 0 := by
  unfold Parameters.native MeasuredUncompute.Recompute.Hybrid.Native.native at path ⊢
  exact StoredWordInput.pure_classical_weight _ path

lemma code_classical_le (kind : Kind)
    (path : (physical.code (services := services) kind).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((physical.code (services := services) kind).resourcePool path) ≤ 2 * capacity + 5 := by
  unfold Parameters.code at path ⊢
  have actual := Call.ClassicalResources.code_classical_le physical.frame physical.children
    physical.stream physical.width physical.widthBound 0
    (fun child => (native_classical_zero physical _ child).le)
    (fun child => (native_classical_zero physical _ child).le)
    (fun child => (native_classical_zero physical _ child).le)
    (fun _ child => native_classical_zero physical _ child)
    (fun _ child => native_classical_zero physical _ child)
    (fun _ child => native_classical_zero physical _ child) kind path
  simpa only [Nat.mul_zero, Nat.zero_add] using actual
end
end Parameters.ClassicalResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
