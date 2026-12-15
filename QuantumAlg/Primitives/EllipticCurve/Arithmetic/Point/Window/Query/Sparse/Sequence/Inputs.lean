/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record.Inputs
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Reset.Storage.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Frame

/-! # Original physical table and feedback inputs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
namespace Point.Window.Query.Sparse.Sequence
noncomputable section
open Execution ClassicalWorkspace EncodedBit BinaryLabelEncoding
open EncodedBit.WindowLookup

/-- Actual feedback cells furnish the complete full-mask result frame. -/
def feedbackResults {ctx : RuntimeCtx .quantum} {capacity parityCount : Nat}
    (feedback : Sampling.Storage.Frame ctx capacity capacity parityCount) :
    Reset.Storage.ResultFrame ctx capacity where
  output := feedback.output
  mask := feedback.resetMask
  outputDistinct := feedback.outputDistinct
  outsideMask index := by
    intro equal
    have shapes := CStorageRef.storageRef_shape_eq_of_key
      (feedback.output index).toCStorageRef feedback.resetMask.toCStorageRef equal
    cases shapes

/-- The actual transported table and freshly allocated feedback cells supply the query refs. -/
def allocatedInputs {capacity highRemaining lowWidth : Nat} {ctx : RuntimeCtx .quantum}
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (stream : Fin 2) (bounded : highRemaining + lowWidth ≤ 15)
    (fits : 2 ^ lowWidth ≤ capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (2 ^ (highRemaining + lowWidth + 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (2 ^ lowWidth)) :
    Inputs capacity ctx where
  stream := stream
  highRemaining := highRemaining
  lowWidth := lowWidth
  bounded := bounded
  fits := fits
  sameWires := same
  arrays := table.arrays
  output := feedback.output
  mask := feedback.resetMask
  parity := feedback.parity
  temporary := feedback.temporary

end
end Point.Window.Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic
