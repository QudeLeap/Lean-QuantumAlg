/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Consumed

/-! # The actual swap advances the original source cut by exactly its measured window width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma tuple_zero_coordinates (width : Nat) (index : Fin width) :
    tupleCoordinates width (Partner.zeroBits width) index = 0 := by
  induction width with
  | zero => exact Fin.elim0 index
  | succ width ih =>
      refine Fin.cases ?_ (fun bit => ?_) index
      · exact tupleCoordinates_head width 0 (Partner.zeroBits width)
      · exact (tupleCoordinates_tail width 0 (Partner.zeroBits width) bit).trans (ih bit)

private def CutLabel {S : Register} {width : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (cut : Nat)
    (original current : S.Index) : Prop :=
  ∀ bit : Fin width,
    (BinaryBasis.bigEndianEquiv width).symm (coordinates current) bit =
      if bit.val < cut then 0 else
        (BinaryBasis.bigEndianEquiv width).symm (coordinates original) bit

private def canonicalCutLabel {S : Register} {width : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (cut : Nat) (original : S.Index) :
    S.Index :=
  coordinates.symm ((BinaryBasis.bigEndianEquiv width) fun bit => if bit.val < cut then 0
    else (BinaryBasis.bigEndianEquiv width).symm (coordinates original) bit)

private lemma canonical_cut_label_spec {S : Register} {width : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (cut : Nat) (original : S.Index) :
    CutLabel coordinates cut original (canonicalCutLabel coordinates cut original) := by
  intro bit
  unfold canonicalCutLabel
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

private lemma cut_label_eq_canonical {S : Register} {width : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (cut : Nat) (original current : S.Index)
    (entry : CutLabel coordinates cut original current) :
    current = canonicalCutLabel coordinates cut original := by
  apply coordinates.injective
  apply (BinaryBasis.bigEndianEquiv width).symm.injective
  funext bit
  exact (entry bit).trans ((canonical_cut_label_spec coordinates cut original bit).symm)

private lemma cut_label_width_cast {S : Register} {width other : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (same : width = other)
    (cut : Nat) (original current : S.Index) :
    CutLabel (coordinates.trans (finCongr (congrArg (Nat.pow 2) same))) cut original current ↔
      CutLabel coordinates cut original current := by
  cases same
  rfl

private lemma cut_label_selected_original {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (original current : S.Index) (cut : CutLabel coordinates before original current) :
    (segmentPartition before active later (coordinates current)).1 =
      (segmentPartition before active later (coordinates original)).1 := by
  apply selected_digit_of_still_unconsumed coordinates current original
  intro bit
  let position := Fin.natAdd before (Fin.castAdd later bit)
  have remaining : ¬ position.val < before := by
    change ¬ before + bit.val < before
    omega
  exact (cut position).trans (ite_eq_right remaining)

private lemma terminal_cut_labels_agree {S : Register} {width : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (first last left right : S.Index)
    (leftCut : CutLabel coordinates width first left)
    (rightCut : CutLabel coordinates width last right) :
    left = right := by
  apply coordinates.injective
  apply (BinaryBasis.bigEndianEquiv width).symm.injective
  funext bit
  exact ((leftCut bit).trans (ite_eq_left bit.isLt)).trans
    (((rightCut bit).trans (ite_eq_left bit.isLt)).symm)

private lemma terminal_cut_pair_fiber {Physical S Reference : Register} {width : Nat}
    (coordinates : S.Index ≃ (Qubits width).Index) (first last left right : S.Index)
    (leftCut : CutLabel coordinates width first left)
    (rightCut : CutLabel coordinates width last right)
    (leftPhysical rightPhysical : Physical.Index) (leftRef rightRef : Reference.Index) :
    ((leftPhysical, (left, leftRef)) : (Physical.prod (S.prod Reference)).Index) =
      (rightPhysical, (right, rightRef)) ↔
      ((leftPhysical, leftRef) : (Physical.prod Reference).Index) = (rightPhysical, rightRef) := by
  constructor
  · intro same
    exact congrArg (fun index : (Physical.prod (S.prod Reference)).Index =>
      (index.1, index.2.2)) same
  · intro same
    have auxiliary := terminal_cut_labels_agree coordinates first last left right leftCut rightCut
    have position := congrArg (fun index : (Physical.prod Reference).Index => index.1) same
    have reference := congrArg (fun index : (Physical.prod Reference).Index => index.2) same
    exact Prod.ext position (Prod.ext auxiliary reference)

private lemma selected_feed_advances_cut_label {ctx : RuntimeCtx .quantum}
    {totalBits before active later : Nat} {S : Register}
    (ports : Ports ctx totalBits active)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (Reference : Register) (input : (ctx.register.prod (S.prod Reference)).Index)
    (original : S.Index)
    (clear : (bankCoordinates ports.wires ports.qubits input.1).1 = Partner.zeroBits active)
    (entry : CutLabel coordinates before original input.2.1) :
    let partition := coordinates.trans (segmentPartition before active later)
    let fed := selectedFeedBasis ports partition Reference input
    CutLabel coordinates (before + active) original fed.2.1 := by
  intro partition fed index
  have within := index.isLt
  by_cases earlier : index.val < before
  · let prior : Fin before := ⟨index.val, earlier⟩
    have selected : Fin.castAdd (active + later) prior = index := Fin.ext rfl
    have preserved := selected_feed_saved_prefix ports coordinates Reference input clear prior
    rw [selected] at preserved
    exact preserved.trans ((entry index).trans (by simp [earlier, show index.val < before +
      active from by omega]))
  · by_cases current : index.val < before + active
    · let bit : Fin active := ⟨index.val - before, by omega⟩
      have selected : Fin.natAdd before (Fin.castAdd later bit) = index := by
        apply Fin.ext
        change before + (index.val - before) = index.val
        omega
      have cleared := selected_feed_blanks_consumed_slice ports coordinates Reference input
        clear bit
      rw [selected] at cleared
      exact cleared.trans ((tuple_zero_coordinates active bit).trans (ite_eq_left current).symm)
    · let bit : Fin later := ⟨index.val - (before + active), by omega⟩
      have selected : Fin.natAdd before (Fin.natAdd active bit) = index := by
        apply Fin.ext
        change before + (active + (index.val - (before + active))) = index.val
        omega
      have untouched := selected_feed_saved_suffix ports coordinates Reference input clear bit
      rw [selected] at untouched
      exact untouched.trans ((entry index).trans (by simp [earlier, current]))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
