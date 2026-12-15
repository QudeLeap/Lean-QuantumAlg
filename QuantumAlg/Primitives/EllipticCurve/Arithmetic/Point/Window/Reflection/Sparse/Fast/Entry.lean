/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Reflection.Sparse.Fast.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Columns.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Reflection.EntrySupport

/-! # Reference-preserving fast reflection on the actual query entry column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Reflection.Sparse

noncomputable section

open Execution EncodedBit EncodedBit.WindowLookup Query.Sparse.Inputs

lemma fastProgram_entry_reference {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (data : Query.Sparse.Finish.WordInputs params capacity)
    (environment : OracleModel.empty.Interpretation) {Reference : Register}
    (reference : Reference.Index) :
    let entry := reflectionEntry physical data
    let program := StoredPhase.nativeAt (encoding := encoding capacity)
      (QubitLayout.canonical _) physical.sameWires (fastProgram params physical.within)
    HilbertOperator.applyVec
      (UnitaryOperator.prodTensor (program.matrix environment) (1 : UnitaryOperator Reference) :
        HilbertOperator (ctx.register.prod Reference))
      (Call.Sparse.Division.vector physical entry (Reference := Reference) reference) =
      Call.Sparse.Division.vector physical (step params physical.within entry)
        (Reference := Reference) reference := by
  intro entry program
  exact Call.Sparse.Division.native_reference (Reference := Reference)
    physical (fastProgram params physical.within) environment entry
    (step params physical.within entry)
    (fastProgram_ket params physical.within environment entry
      (reflection_entry_work1_zero physical data)
      (reflection_entry_work2_canonical physical data)) reference

end
end Reflection.Sparse
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
