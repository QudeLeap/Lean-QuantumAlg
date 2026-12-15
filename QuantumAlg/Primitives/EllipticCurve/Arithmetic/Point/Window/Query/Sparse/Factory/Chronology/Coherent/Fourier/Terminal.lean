/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Fourier
import all QuantumAlg.Primitives.EllipticCurve.FullRange.Readout

/-! # Two complete actual retained rows are the original negative Fourier coefficient -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

private lemma negative_retained_native_entry (width : Nat) (row column : Fin (2 ^ width)) :
    Partner.fullRows true width row ((binaryEquiv width).symm column) =
      (star (QFTOperator width)) row column := by
  unfold Partner.fullRows
  rw [Equiv.apply_symm_apply]
  exact congrArg (fun operation : UnitaryOperator (Qubits width) => operation row column)
    (QuantumFourierTransform.Native.qftNative_inverseCircuit_binaryMatrix .empty width
      OracleModel.emptyInterpretation)

private lemma paired_retained_rows_complete {ctx : RuntimeCtx .quantum}
    {width active : Nat} (ports : Ports ctx width active) (store : Store ctx)
    (branch : Branch width) :
    retainedStreamRow ports 0 width (Nat.le_refl width) store
        ((binaryEquiv width).symm branch.1) *
      retainedStreamRow ports 1 width (Nat.le_refl width) store
        ((binaryEquiv width).symm branch.2) =
      readoutCoefficient width
        (Decode.storedFrequency ports.results 0 store,
          Decode.storedFrequency ports.results 1 store) branch := by
  rw [complete_retained_stream_row, complete_retained_stream_row,
    negative_retained_native_entry, negative_retained_native_entry]
  unfold readoutCoefficient
  rw [UnitaryOperator.tensor_apply]
  simp only [Equiv.symm_apply_apply]

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
