/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Target
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Setter

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.WordUpdate
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Inversion.Normal.Readout.Seeded

/-!
# Complete final ordinary query targets on the original full seeded labels

Occurrence 4 reads actual column 4 (Qx+1) into X. Occurrence 5 reads column 1
(-Qy) into Y. The arithmetic is the actual full-word selected modular sum;
inactive digits preserve the complete original label. No returned-state or
operator equality is requested from a caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Finish
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- Exactly the original finite input words, flags, address and their numerical domain. -/
structure WordInputs (params : Arithmetic.Sparse.Parameters) (capacity : Nat) where
  input : Fin (2 ^ capacity)
  numerator : Fin (2 ^ capacity)
  flags : Frame.Controls
  address : Address
  seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity
  inputBound : input.val < Arithmetic.Sparse.modulus params
  numeratorBound : numerator.val < Arithmetic.Sparse.modulus params

/-- Genuine independent full-capacity modular output of the selected original stored word. -/
def modularSumWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (left right : Fin (2 ^ capacity)) :
    Fin (2 ^ capacity) :=
  ⟨(left.val + right.val) % Arithmetic.Sparse.modulus params,
    (Nat.mod_lt _ (Arithmetic.Sparse.modulus_positive params)).trans
      ((Arithmetic.Sparse.modulus_lt_capacity params).trans_le
        (Nat.pow_le_pow_right (by decide) within))⟩

lemma query4_column : QueryColumns.column (4 : Fin 6) = 4 := rfl
lemma query5_column : QueryColumns.column (5 : Fin 6) = 1 := rfl

/-- The genuine finite modular output exposes its exact original Nat value. -/
lemma modularSumWord_value (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (left right : Fin (2 ^ capacity)) :
    (modularSumWord params within left right).val =
      (left.val + right.val) % Arithmetic.Sparse.modulus params := rfl

/-- A fvar finite-word calculation, independent of any Window/State/operator context. -/
lemma finite_modular_eq (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (actual left right : Fin (2 ^ capacity))
    (value : actual.val = (left.val + right.val) % Arithmetic.Sparse.modulus params) :
    actual = modularSumWord params within left right :=
  Fin.ext (value.trans (modularSumWord_value params within left right).symm)

/-- A finite observed-word equality transports the actual modular result in a small context. -/
lemma finite_modular_eq_of_read (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (actual selected observed original : Fin (2 ^ capacity))
    (numeric : actual.val = (selected.val + observed.val) % Arithmetic.Sparse.modulus params)
    (read : observed = original) :
    actual = modularSumWord params within selected original := by
  subst observed
  exact finite_modular_eq params within actual selected original numeric

/-- The actual finite work2 read and update, independent of the quantum operator context. -/
lemma seeded_modular_work2_update (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (data : WordInputs params capacity)
    (actual selected : Fin (2 ^ capacity))
    (numeric : actual.val = (selected.val +
      (Frame.work2 (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        data.seedWithin data.input data.numerator data.flags)).val) %
          Arithmetic.Sparse.modulus params) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .work2) actual
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        (modularSumWord params within selected data.input)
        data.numerator data.flags data.address := by
  have word := finite_modular_eq_of_read params within actual selected _ data.input numeric
    (Inversion.Normal.Readout.seeded_work2 (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin data.input data.numerator data.flags)
  rw [word]
  exact Inversion.Normal.Readout.seeded_window_setWork2 (Arithmetic.Sparse.modulus params) capacity
    data.seedWithin data.input data.numerator data.flags
    (modularSumWord params within selected data.input) (data.address, 0)

/-- The actual finite numerator read and update, independent of the quantum operator context. -/
lemma seeded_modular_numerator_update (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) (data : WordInputs params capacity)
    (actual selected : Fin (2 ^ capacity))
    (numeric : actual.val = (selected.val +
      (Frame.numerator (Inversion.Normal.Readout.seeded (Arithmetic.Sparse.modulus params) capacity
        data.seedWithin data.input data.numerator data.flags)).val) %
          Arithmetic.Sparse.modulus params) :
    resultSetConstant (Window.resultWord (Nat.le_refl capacity) .numerator) actual
        (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
          data.input data.numerator data.flags data.address) =
      seededQueryRaw (Arithmetic.Sparse.modulus params) capacity data.seedWithin
        data.input
        (modularSumWord params within selected data.numerator) data.flags data.address := by
  have word := finite_modular_eq_of_read params within actual selected _ data.numerator numeric
    (Inversion.Normal.Readout.seeded_numerator (Arithmetic.Sparse.modulus params) capacity
      data.seedWithin data.input data.numerator data.flags)
  rw [word]
  exact Inversion.Normal.Readout.seeded_window_setNumerator (Arithmetic.Sparse.modulus params)
    capacity
    data.seedWithin data.input data.numerator data.flags
    (modularSumWord params within selected data.numerator) (data.address, 0)

/-- Compose actual paid encoded columns on the same physical layout and Reference. -/
lemma encoded_column_of_bool {Data : Type} {encoding : BinaryLabelEncoding Data}
    {ctx : RuntimeCtx .quantum} (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (reference : Reference.Index)
    (operator : HilbertOperator (ctx.register.prod Reference)) (width : Nat)
    (initial active : Data) (selected : Bool)
    (whenTrue : selected = true →
      operator.applyVec (encodedReferenceVector physical sameWires initial reference) =
        RuntimeTable.paidScaledVector width
          (encodedReferenceVector physical sameWires active reference))
    (whenFalse : selected = false →
      operator.applyVec (encodedReferenceVector physical sameWires initial reference) =
        RuntimeTable.paidScaledVector width
          (encodedReferenceVector physical sameWires initial reference)) :
    operator.applyVec (encodedReferenceVector physical sameWires initial reference) =
      RuntimeTable.paidScaledVector width
        (encodedReferenceVector physical sameWires (if selected then active else initial)
          reference) := by
  cases selected
  · exact whenFalse rfl
  · exact whenTrue rfl

end
end Query.Sparse.Finish
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
