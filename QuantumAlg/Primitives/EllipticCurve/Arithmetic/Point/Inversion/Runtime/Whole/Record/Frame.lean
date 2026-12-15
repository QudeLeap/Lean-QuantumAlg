/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Values.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Whole.Source.Values
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Load
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Runtime.Unload.Source
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Initial.Length.Write

/-!
# Complete structural reads after both actual six-stage EEA records

The final source stage consumes the real preceding Store. Its frame equation
completes the already established prefix preservation, so the returned record
retains every structural read outside the two constant cells and scratch.
The statement covers either role and every intrinsic width, including zero;
it does not assume preparation, a modulus value or quantum initialization.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

namespace Inversion.Runtime.Whole

noncomputable section

open Execution EncodedBit GateSpec ClassicalRoutines.CounterDispatch
open MAU.Inversion.SharedEEA

variable {w width : Nat} {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (role : FoldPlacement.Role) (within : width ≤ w + 1)
  (sameWires : (QubitLayout.canonical (RuntimeBank.prefixEncoding w).width).toQuantum.wires =
    ctx.quantumLayout.wires)
  (refs : Constants.Refs ctx (w + 1)) (scratch : CWriteRef ctx .bit)

/-- The forward record preserves the complete read through its actual terminal unload. -/
lemma whole_forwardRecord_read (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    ((forwardRecord (services := services) role within sameWires refs scratch store).1).read
      observed = store.read observed := by
  have prefixRead := forward_unload_prefix_frame (services := services)
    role within sameWires refs scratch (Runtime.sourceLoadChunks within)
    [⟨none, InitialLengthWrite.gates width⟩] store observed
    halfSeparate plusSeparate scratchSeparate
  exact (sourceStore_read (services := services) role within sameWires refs scratch false
    (UnloadSource.outputChunks within) _ observed scratchSeparate).trans prefixRead

/-- The fresh reverse record preserves the complete read through its actual terminal main load. -/
lemma whole_backwardRecord_read (store : Store ctx) {shape : CShape}
    (observed : CInputRef ctx shape)
    (halfSeparate : refs.half.key ∉ observed.storageKeys)
    (plusSeparate : refs.plus.key ∉ observed.storageKeys)
    (scratchSeparate : scratch.key ∉ observed.storageKeys) :
    ((backwardRecord (services := services) role within sameWires refs scratch store).1).read
      observed = store.read observed := by
  have prefixRead := backward_main_prefix_frame (services := services)
    role within sameWires refs scratch (UnloadSource.outputChunks within)
    [⟨none, InitialLengthWrite.gates width⟩] store observed
    halfSeparate plusSeparate scratchSeparate
  exact (sourceStore_read (services := services) role within sameWires refs scratch true
    (Runtime.sourceLoadChunks within) _ observed scratchSeparate).trans prefixRead

end

end Inversion.Runtime.Whole

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
