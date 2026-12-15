/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Protection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-! # Five actual storage conditions for every allocated query occurrence and returned Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
noncomputable section

/-- All five actual storage conditions follow from the original allocated frames. -/
lemma allocated_query_storage (params : Arithmetic.Sparse.Parameters)
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (highRemaining lowWidth : Nat) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth))
    (curve : CurveSpec capacity) (sameModulus : Arithmetic.Sparse.modulus params =
      curve.field.modulus) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (store : Store ctx)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point store) (occurrence : Fin 6) :
    RuntimeTable.CycleStorage
      ((Query.Sparse.Sequence.allocatedInputs same stream bounded fits table feedback).parameters
        occurrence) store (Arithmetic.Sparse.modulus params) := by
  constructor
  · intro top address
    exact (table.runtimeTableValue_canonical curve point store values
      (QueryColumns.column occurrence) top address).trans_eq sameModulus.symm
  · exact feedback.outputDistinct
  · exact RuntimeTable.splitInputs_stored_protection (ctx := ctx) (wordWidth := capacity)
      (lowWidth := lowWidth) (highRemaining := highRemaining)
      (table.arrays.column (QueryColumns.column occurrence)) feedback.resetMask feedback.parity
      feedback.temporary feedback.parityDistinct feedback.temporaryDifferent
  · exact RuntimeTable.splitInputs_stored_output_free (ctx := ctx) (wordWidth := capacity)
      (lowWidth := lowWidth) (highRemaining := highRemaining)
      (table.arrays.column (QueryColumns.column occurrence)) feedback.output
  · exact RuntimeTable.splitInputs_stored_mask_free (ctx := ctx) (wordWidth := capacity)
      (lowWidth := lowWidth) (highRemaining := highRemaining)
      (table.arrays.column (QueryColumns.column occurrence)) feedback.resetMask

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
