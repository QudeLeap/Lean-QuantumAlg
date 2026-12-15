/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.EventLedger

/-! # Literal native labels of each paid signed-reduction phase -/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native

open Execution Modular.Reduce.Native
open NumberTheory.XGCD.Native (nativeEvent literal_width_after_widening split_two_native)

noncomputable section

variable (model : ExecutionModel) [BitWord.Selected model]

private lemma signed_width_literal (width : Nat) : signedWidth width = width + 3 :=
  literal_width_after_widening width

private lemma magnitude_literal_max (width : Nat) :
    ResourcePool.max (ResourcePool.ofList (signedMagnitudeEvents model width true))
      (ResourcePool.ofList (signedMagnitudeEvents model width false)) =
    ResourcePool.ofList (signedMagnitudeEvents model width true) := by
  classical
  unfold ResourcePool.max
  apply Multiset.eq_union_left
  simp only [signedMagnitudeEvents, Bool.false_eq_true, ite_false, ite_true,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, add_zero]
  exact Multiset.le_add_right _ _

private lemma correction_literal_max (width : Nat) :
    ResourcePool.max (ResourcePool.ofList (finalCorrectionEvents model width true))
      (ResourcePool.ofList (finalCorrectionEvents model width false)) =
    ResourcePool.ofList (finalCorrectionEvents model width true) +
      ResourcePool.ofList (finalCorrectionEvents model width false) := by
  classical
  unfold ResourcePool.max
  symm
  apply Multiset.add_eq_union_iff_disjoint.mpr
  rw [Multiset.disjoint_left]
  intro event negative positive
  have named : event = nativeEvent model (.wordUnary .copy width) := by
    simpa [finalCorrectionEvents, ResourcePool.ofList, nativeEvent] using positive
  subst event
  simp [finalCorrectionEvents, negativeCorrectionEvents, reductionEvents, ResourcePool.ofList,
    nativeEvent, BitWord.selectedCoordinate, cast_inj] at negative

private def signedReductionLedger (width : Nat) : ResourcePool model :=
  ResourcePool.ofCounts [
    (nativeEvent model (.wordUnary .complement (width + 3)), 2),
    (nativeEvent model (.wordUnary .shiftRight (width + 3)), 1),
    (nativeEvent model (.wordUnary .increment (width + 3)), 2),
    (nativeEvent model (.wordBinary .lessThan (width + 3)), 1),
    (nativeEvent model (.bit .not), 1),
    (nativeEvent model (.wordUnary .copy (width + 3)), 1),
    (nativeEvent model (.divRem (width + 3) (width + 1)), 1),
    (nativeEvent model (.wordResize (width + 1) width), 2),
    (nativeEvent model (.wordResize width (width + 1)), 1),
    (nativeEvent model (.wordBinary .sub (width + 1)), 1),
    (nativeEvent model (.divRem (width + 1) (width + 1)), 1),
    (nativeEvent model (.wordUnary .copy width), 1)]

/-- Both branch maxima retain exactly the native tags included in the independent allowance. -/
private lemma signed_reduction_event_ledger (width : Nat) :
    signedReductionEnvelope model width = signedReductionLedger model width := by
  unfold signedReductionEnvelope
  rw [magnitude_literal_max, correction_literal_max]
  simp [signedReductionLedger, signClassificationEvents, signedMagnitudeEvents,
    signed_width_literal, finalCorrectionEvents, negativeCorrectionEvents, reductionEvents,
    nativeEvent, ResourcePool.ofCounts, split_two_native]
  abel

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
