/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference

/-! # Scaled reference vectors preserve complete data-label equalities -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup

/-- An actual data-label equality is retained by the Reference encoding and scalar. -/
lemma scaled_encoded_reference_congr {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} (layout : QubitLayout encoding.width)
    (sameWires : layout.toQuantum.wires = ctx.quantumLayout.wires) (coefficient : ℂ)
    {Reference : Register} (reference : Reference.Index)
    {left right : Data} (same : left = right) :
    coefficient • encodedReferenceVector layout sameWires left
        (Reference := Reference) reference =
      coefficient • encodedReferenceVector layout sameWires right
        (Reference := Reference) reference :=
  congrArg (fun value : Data => coefficient •
    encodedReferenceVector layout sameWires value (Reference := Reference) reference) same

/-- The exact original Call-vector encoding preserves a complete numerical label equality. -/
lemma scaled_sparse_call_vector_label_congr
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (coefficient : ℂ)
    {Reference : Register} (reference : Reference.Index)
    {left right : Raw capacity} (same : left = right) :
    coefficient • Call.Sparse.Division.vector physical left reference =
      coefficient • Call.Sparse.Division.vector physical right reference :=
  scaled_encoded_reference_congr (Data := Raw capacity) (encoding := Window.encoding capacity)
    (ctx := ctx) (QubitLayout.canonical _) physical.sameWires coefficient
    (Reference := Reference) reference same

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
