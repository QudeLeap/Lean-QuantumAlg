/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.EventLedger

/-! # Literal events of the checked inverse with a paid borrowed-modulus copy -/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared

open Execution SignedReduction.Native
open QuantumAlg.ClassicalRoutines.NumberTheory.XGCD.Native
  (nativeEvent initializationLedger activeLedger outputLedger widened_raw_event_ledger)

noncomputable section

variable (model : ExecutionModel) [BitWord.Selected model]

private def sharedCheckedOpening (width : Nat) : ResourcePool model :=
  ResourcePool.ofList [nativeEvent model (.wordUnary .copy (width + 1))]

private def sharedCheckedResize (width : Nat) : ResourcePool model :=
  ResourcePool.ofList [nativeEvent model (.wordResize width (width + 1))]

private def sharedCheckedRaw (width : Nat) : ResourcePool model :=
  let divisor := width + 1
  let coefficient := width + 3
  initializationLedger model divisor coefficient +
    (ResourcePool.scale (2 * divisor + 1) (activeLedger model divisor coefficient) +
      outputLedger model divisor coefficient)

private def sharedCheckedDecision (width : Nat) : ResourcePool model :=
  ResourcePool.ofList
    [nativeEvent model (.wordUnary .increment (width + 1)),
      nativeEvent model (.wordBinary .equal (width + 1))]

private def sharedCheckedInverseLedger (width : Nat) : ResourcePool model :=
  sharedCheckedOpening model width +
    ((sharedCheckedResize model width + sharedCheckedRaw model width) +
      (sharedCheckedDecision model width + signedReductionLedger model width))

omit [BitWord.Selected model] in
private lemma pool_max_zero (pool : ResourcePool model) : ResourcePool.max pool 0 = pool := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  simp only [ResourcePool.count_max, ResourcePool.count_zero, Nat.max_zero]

private lemma selection_literal (width : Nat) :
    checkedSelectionEnvelope model width =
      sharedCheckedDecision model width + signedReductionLedger model width := by
  rw [checkedSelectionEnvelope, signed_reduction_event_ledger, pool_max_zero]
  all_goals rfl

/-- The real checked inverse charges the copied modulus, widened engine and eventual decision. -/
private lemma shared_checked_inverse_event_ledger (width : Nat) :
    checkedInverseEnvelope model width = sharedCheckedInverseLedger model width := by
  unfold checkedInverseEnvelope sharedCheckedInverseLedger sharedCheckedRaw
  rw [widened_raw_event_ledger, selection_literal]
  all_goals rfl

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
