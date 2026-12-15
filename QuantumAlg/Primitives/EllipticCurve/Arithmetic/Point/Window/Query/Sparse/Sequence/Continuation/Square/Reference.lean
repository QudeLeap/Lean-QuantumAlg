/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Components.Encoded.Circuit.Reference

/-!
# Full original Window and Reference action of the paid negative square

The original point label supplies its actual selected source and accumulator.
The real point program is lifted over the complete existing address and extra
systems, and then placed on the same owned bank. The external Reference is
unchanged. No execution or correctness certificate is supplied by the caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution EncodedBit
open Query.Sparse.Source.Word

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx)

/-- The independent finite subtraction uses the real source, accumulator and existing E bit. -/
def value (state : Raw capacity) : Arithmetic.Sparse.Word params :=
  let grouped := (Placement.layout physical.within ports).grouping state.1
  Arithmetic.Sparse.Accumulate.Inverse.differenceWord params grouped.1.1.1.1
    grouped.1.1.1.1 grouped.1.1.1.2 ((outer physical).get grouped.2.2)

/-- Only the actual original target field is updated; the full external suffix remains present. -/
def step (state : Raw capacity) : Raw capacity :=
  (WindowLookup.resultSetConstant (fieldTarget physical.within ports)
    (value physical state) state.1, state.2)

/-- The actual square program consumes the entire original Window label and keeps its suffix. -/
lemma sparse_window_square_program_ket (environment : OracleModel.empty.Interpretation)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state.1 = false)
    (copyZero : ports.multiplier.fieldValue (Arithmetic.Sparse.width params) state.1 =
      Arithmetic.Sparse.Horner.zeroWord params)
    (sourceCanonical : Arithmetic.Sparse.Canonical params
      ((Placement.layout physical.within ports).grouping state.1).1.1.1.1)
    (targetCanonical : Arithmetic.Sparse.Canonical params
      ((Placement.layout physical.within ports).grouping state.1).1.1.1.2) :
    (program physical).applyNormalized environment (Call.Phase.Window.ket state) =
      Call.Phase.Window.ket (step physical state) := by
  apply UnitaryCircuit.Realizes.onBinaryPrefix_applyNormalized_encoded_ket_of_eq
    (Frame.encoding capacity) (.prod addressEncoding (extraEncoding capacity))
  exact Point.Native.SparseAccumulate.Square.point_sparse_square_state_ket params
    physical.within ports physical.odd (outer physical) environment state.1 clean copyZero
    sourceCanonical targetCanonical

/-- The literal native operator preserves every Reference coordinate at the full physical label. -/
lemma sparse_window_square_native_reference {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (store : Store ctx)
    (state : Raw capacity)
    (clean : ∀ index : Fin 3, (arithmeticFlag capacity index).get state.1 = false)
    (copyZero : ports.multiplier.fieldValue (Arithmetic.Sparse.width params) state.1 =
      Arithmetic.Sparse.Horner.zeroWord params)
    (sourceCanonical : Arithmetic.Sparse.Canonical params
      ((Placement.layout physical.within ports).grouping state.1).1.1.1.1)
    (targetCanonical : Arithmetic.Sparse.Canonical params
      ((Placement.layout physical.within ports).grouping state.1).1.1.1.2)
    {Reference : Register} (reference : Reference.Index) :
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (physical.nativeOperator (program physical) environment store)
        (1 : UnitaryOperator Reference) : HilbertOperator (ctx.register.prod Reference))
      (windowReferenceVector physical state reference) =
      windowReferenceVector physical (step physical state) reference :=
  UnitaryCircuit.equalWires_reference_ket_of_eq ctx.quantumLayout physical.sameWires
    (program physical) environment.quantum state (step physical state)
    (sparse_window_square_program_ket physical environment.quantum state clean copyZero
      sourceCanonical targetCanonical) reference

end
end Query.Sparse.SubtractSquare
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
