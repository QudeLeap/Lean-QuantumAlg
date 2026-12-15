/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field.Bounds

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Frame

/-!
# Complete capacity-word interpretation of the actual square target update

Only the selected low field systems are changed. Every higher original
capacity position remains in the real bank. A zero high part is used only
to interpret a canonical complete word, never to delete a physical system.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseAccumulate.Square

noncomputable section

open QuantumAlg.EncodedBit
open Window.Query.Sparse.Source.Word

variable (params : Sparse.Parameters) {capacity : Nat}
  (within : Sparse.width params ≤ capacity) (ports : PortAssignment)

/-- An update of the original field is exactly a full target update at its actual complete read. -/
lemma point_sparse_square_field_full_setter (value : Sparse.Word params)
    (state : Frame.Raw capacity) :
    let after := WindowLookup.resultSetConstant (fieldTarget within ports) value state
    WindowLookup.resultSetConstant (fullTarget capacity ports.target)
      (ports.target.value after) state = after := by
  intro after
  refine WindowLookup.resultSetConstant_eq_of_readouts
    (Frame.encoding_surjective capacity) (fullTarget capacity ports.target)
    (WordPort.bit_index_injective capacity ports.target) _ state after ?_ ?_
  · intro index
    exact WordPort.bit_get capacity ports.target index after
  · intro observed outside
    exact WindowLookup.resultSetConstant_observed (fieldTarget within ports) value observed
      (fun index => outside (Frame.Field.index within index)) state

/-- The original selected field reads the independently supplied finite update value. -/
lemma point_sparse_square_field_read (value : Sparse.Word params) (state : Frame.Raw capacity) :
    ports.target.fieldValue (Sparse.width params)
      (WindowLookup.resultSetConstant (fieldTarget within ports) value state) = value := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (WordPort.fieldBit_get within ports.target index _).symm.trans
    (WindowLookup.resultSetConstant_get (fieldTarget within ports)
      (WordPort.fieldBit_index_injective within ports.target) value state index)

/-- Original high zeros remain zero while every updated low bit has the exact new value. -/
lemma point_sparse_square_field_full_value (value : Sparse.Word params) (state : Frame.Raw capacity)
    (targetBound : (ports.target.value state).val < 2 ^ Sparse.width params) :
    (ports.target.value
      (WindowLookup.resultSetConstant (fieldTarget within ports) value state)).val = value.val := by
  let after := WindowLookup.resultSetConstant (fieldTarget within ports) value state
  let enlarged : Fin (2 ^ capacity) :=
    ⟨value.val, value.isLt.trans_le (Nat.pow_le_pow_right (by decide) within)⟩
  have lowRead := point_sparse_square_field_read params within ports value state
  have actual : ports.target.value after = enlarged := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    by_cases low : index.val < Sparse.width params
    · exact (Frame.Field.lowWord_testBit (Sparse.width params)
        (ports.target.value after) ⟨index.val, low⟩).symm.trans
        (congrArg (fun word : Sparse.Word params => word.val.testBit index.val) lowRead)
    · have above : Sparse.width params ≤ index.val := Nat.le_of_not_gt low
      have retained := (WordPort.bit_get capacity ports.target index after).symm.trans
        ((WindowLookup.resultSetConstant_observed (fieldTarget within ports) value
          (ports.target.bit capacity index) (fun selected same => by
            change (ports.target.bit capacity (Frame.Field.index within selected)).wire =
              (ports.target.bit capacity index).wire at same
            have position := congrArg Fin.val (WordPort.bit_index_injective capacity
              ports.target same)
            have bound := selected.isLt
            change selected.val = index.val at position
            omega) state).trans (WordPort.bit_get capacity ports.target index state))
      have beforeZero := Nat.testBit_eq_false_of_lt
        (targetBound.trans_le (Nat.pow_le_pow_right (by decide) above))
      have afterZero := Nat.testBit_eq_false_of_lt
        (value.isLt.trans_le (Nat.pow_le_pow_right (by decide) above))
      exact retained.trans (beforeZero.trans afterZero.symm)
  exact congrArg Fin.val actual


private lemma difference_value (source target : Sparse.Word params) (selected : Bool) :
    (Sparse.Accumulate.Inverse.differenceWord params source source target selected).val =
      if selected then
        (target.val + Sparse.modulus params -
          (source.val * source.val) % Sparse.modulus params) % Sparse.modulus params
      else target.val := by
  cases selected <;> rfl

/-- Canonical full payload reads give the exact independent intrinsic square difference. -/
lemma point_sparse_square_difference_full_value (state : Frame.Raw capacity) (selected : Bool)
    (sourceBound : (ports.source.value state).val < Sparse.modulus params)
    (targetBound : (ports.target.value state).val < Sparse.modulus params) :
    let grouped := (Placement.layout within ports).grouping state
    (Sparse.Accumulate.Inverse.differenceWord params grouped.1.1.1.1 grouped.1.1.1.1
      grouped.1.1.1.2 selected).val =
      if selected then
        ((ports.target.value state).val + Sparse.modulus params -
          ((ports.source.value state).val * (ports.source.value state).val) %
            Sparse.modulus params) % Sparse.modulus params
      else (ports.target.value state).val := by
  intro grouped
  have sourceRead : grouped.1.1.1.1.val = (ports.source.value state).val :=
    (congrArg Fin.val (Placement.grouping_source within ports state)).trans
      (WordPort.fieldValue_val_of_lt (Sparse.width params) ports.source state
        (sourceBound.trans (Sparse.modulus_lt_capacity params)))
  have targetRead : grouped.1.1.1.2.val = (ports.target.value state).val :=
    (congrArg Fin.val (Placement.grouping_target within ports state)).trans
      (WordPort.fieldValue_val_of_lt (Sparse.width params) ports.target state
        (targetBound.trans (Sparse.modulus_lt_capacity params)))
  refine (difference_value params grouped.1.1.1.1 grouped.1.1.1.2 selected).trans ?_
  rw [sourceRead,targetRead]

end
end SparseAccumulate.Square
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
