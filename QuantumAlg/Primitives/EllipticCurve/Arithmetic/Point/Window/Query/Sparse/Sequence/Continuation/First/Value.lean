/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Division.Value
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference

/-!
# Independent complete finite words after the first selected numerical division

Only the actual original digit selects the canonical modular quotient.
The disabled value is the complete original numerator. These are finite
numerical computations; no execution state or child certificate is input.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The same original digit selects the independent canonical first modular quotient. -/
def firstDivisionWord (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address) :
    Fin (2 ^ capacity) :=
  if Control.digitEnabled capacity stream width bounded
      (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity seedWithin
        input numerator flags address) then
    Call.Sparse.Division.quotient params within input numerator
  else numerator

/-- The original numerator bound and actual modular arithmetic preserve the full input domain. -/
lemma firstDivisionWord_lt (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params) :
    (firstDivisionWord params within seedWithin stream width bounded input numerator flags
      address).val < Arithmetic.Sparse.modulus params := by
  unfold firstDivisionWord
  split_ifs
  · let : NeZero (Arithmetic.Sparse.modulus params) :=
      ⟨Nat.ne_of_gt (Arithmetic.Sparse.modulus_positive params)⟩
    exact ZMod.val_lt ((numerator.val : ZMod (Arithmetic.Sparse.modulus params)) *
      (input.val : ZMod (Arithmetic.Sparse.modulus params))⁻¹)
  · exact numeratorBound

/-- The first finite division internally supplies the original third-query input record. -/
def firstDivisionOutputInput (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (seedWithin : (Arithmetic.Sparse.modulus params).size ≤ capacity)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (data : CanonicalInput params capacity) : CanonicalInput params capacity :=
  { input := data.input
    numerator := firstDivisionWord params within seedWithin stream width bounded
      data.input data.numerator (data.control, (false, data.work)) data.address
    control := data.control
    work := data.work
    address := data.address
    inputBound := data.inputBound
    numeratorBound := firstDivisionWord_lt params within seedWithin stream width bounded
      data.input data.numerator (data.control, (false, data.work)) data.address
      data.numeratorBound }

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
