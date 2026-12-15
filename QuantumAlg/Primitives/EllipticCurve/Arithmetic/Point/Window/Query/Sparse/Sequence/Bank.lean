/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Accounting.Context.Bank
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Inputs

/-! # The original physical bank parameters -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Sequence

open Execution EncodedBit EncodedBit.WindowLookup ClassicalWorkspace
open BinaryLabelEncoding

noncomputable section

/-- The original whole bank supplies every real numerator wire; no quantum storage is added. -/
def bankParameters {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (same : (QubitLayout.canonical (encoding capacity).width).toQuantum.wires =
      ctx.quantumLayout.wires)
    (bank : OwnedBank ctx) (wholeBank : bank.layout.wires = ctx.quantumLayout.wires)
    (results : Reset.Storage.ResultFrame ctx capacity) (scratch : CWriteRef ctx .bit)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    Call.Sparse.Parameters params capacity ctx where
  within := within
  odd := odd
  nontrivial := nontrivial
  sameWires := same
  bank := bank
  positions :=
    { toFun := fun index => positionsOfEqualWires
        (QubitLayout.canonical (encoding capacity).width).toQuantum bank.layout
        (same.trans wholeBank.symm) ((Call.Phase.Window.word capacity .numerator).bit index).wire
      inj' := by
        intro left right equal
        apply WordPort.bit_index_injective capacity .numerator
        have wires := (positionsOfEqualWires
          (QubitLayout.canonical (encoding capacity).width).toQuantum bank.layout
          (same.trans wholeBank.symm)).injective equal
        apply Fin.ext
        exact congrArg (fun wire : Fin (encoding capacity).width => wire.val) wires }
  placement := fun index => (wireAtCorrespondingPosition
    (QubitLayout.canonical (encoding capacity).width).toQuantum bank.layout
    (same.trans wholeBank.symm) ((Call.Phase.Window.word capacity .numerator).bit index).wire).symm
  results := results
  scratch := scratch
  stream := stream
  width := width
  widthBound := bounded

end

end Query.Sparse.Sequence
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
