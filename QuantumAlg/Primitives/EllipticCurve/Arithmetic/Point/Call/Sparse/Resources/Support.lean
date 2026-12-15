/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Resources.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Components.Encoded.Circuit.Stored.Native.Resources.Support

/-! # Exact complete fixed Sparse Call measurements and other event coordinates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
namespace Call.Sparse.OtherResources
noncomputable section
open Execution EncodedBit
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (focus : Resource.Event (StoredBits.model services))
  (noGate : ∀ coordinate, focus ≠ .gate coordinate)
  (noClassical : ∀ coordinate, focus ≠ .classicalOperation coordinate)
  (physical : Parameters params capacity ctx)
include noGate noClassical

lemma native_zero (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (path : (physical.native (services := services) program).Path) :
    ResourcePool.count focus ((physical.native (services := services) program).resourcePool
      path) = 0 := by
  unfold Parameters.native MeasuredUncompute.Recompute.Hybrid.Native.native at path ⊢
  exact StoredNative.NonNative.unitary_count_zero focus noGate noClassical _ path

lemma code_count (kind : Kind) (path : (physical.code (services := services) kind).Path) :
    ResourcePool.count focus ((physical.code (services := services) kind).resourcePool path) =
      if Resource.Event.measurement (model := StoredBits.model services) (2 : ℕ+) = focus
        then capacity else 0 := by
  unfold Parameters.code at path ⊢
  exact Call.OtherResources.code_count focus noGate noClassical physical.frame physical.children
    (fun child => native_zero focus noGate noClassical physical physical.normalProgram child)
    (fun child => native_zero focus noGate noClassical physical physical.forwardProgram child)
    (fun child => native_zero focus noGate noClassical physical physical.backwardProgram child)
    (fun selected child => native_zero focus noGate noClassical physical
      (physical.saveProgram selected) child)
    (fun selected child => native_zero focus noGate noClassical physical
      (physical.phaseProgram selected) child)
    (fun selected child => native_zero focus noGate noClassical physical
      (physical.phaseReverseProgram selected) child)
    physical.stream physical.width physical.widthBound kind path
end
end Call.Sparse.OtherResources
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
