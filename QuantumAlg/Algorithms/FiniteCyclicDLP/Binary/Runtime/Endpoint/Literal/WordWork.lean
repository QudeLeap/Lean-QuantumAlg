/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Endpoint.Literal.StaticSize
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Accounting.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Operations
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Integer
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.Word.Split.Resources
import all QuantumAlg.Components.Classical.Word.PowerOfTwo.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Decode.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Bounds
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Negate.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Scale
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Cardinality
import all QuantumAlg.Components.Classical.FirstAccepted.Resources
import all QuantumAlg.Core.Base.Accounting.Weighted
import Mathlib.Algebra.Order.Group.Multiset

/-! # A literal geometry-only cap for classical operations of the actual binary endpoint -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines RetryController
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native

noncomputable section

private lemma operation_weight_le_one {model : ExecutionModel} (event : Resource.Event model) :
    operationWeight event ≤ 1 := by
  cases event <;> simp [operationWeight]

private lemma word_work_le_card {model : ExecutionModel} (pool : ResourcePool model) :
    ResourcePool.weightedCount operationWeight pool ≤ pool.card := by
  induction pool using Multiset.induction_on with
  | empty => rfl
  | cons event tail ih =>
      simp only [ResourcePool.weightedCount, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons]
      exact (Nat.add_le_add (operation_weight_le_one event) ih).trans_eq (Nat.add_comm _ _)

private lemma slot_comparison_work_literal (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : slotComparisonWork model width = 2 * width + 1 := by
  simp only [slotComparisonWork, slotComparisonEnvelope, ConstantWord.envelope,
    ConstantWord.bitEnvelope, ConstantWord.shiftEvent, ConstantWord.incrementEvent,
    ResourcePool.scale, ResourcePool.weightedCount_add, ResourcePool.weightedCount_nsmul,
    ResourcePool.weightedCount_singleton, operationWeight, Nat.mul_one]
  omega

private lemma measured_decode_card (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) :
    (measuredDecodeEnvelope (model := model) (width + width)).card = 4 * width + 1 := by
  simp only [measuredDecodeEnvelope, TerminalDecode.envelope, TerminalDecode.bitEnvelope,
    ResourcePool.scale, ResourcePool.singleton, Multiset.card_add, Multiset.card_nsmul,
    Multiset.card_replicate]
  omega

private lemma floor_prepare_card_le (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) :
    (floorPreparationEnvelope model sourceWidth width).card ≤ 6 * width + 16 := by
  have negation :
      (ResourcePool.max (ResourcePool.ofList (negateEvents model width true))
        (ResourcePool.ofList (negateEvents model width false))).card ≤ 4 :=
    (NumberTheory.Checked.SignedReduction.Native.max_card_le_add _ _).trans_eq (by rfl)
  unfold floorPreparationEnvelope preparationFinalEnvelope
  simp only [Multiset.card_add, measured_decode_card, ResourcePool.singleton,
    Multiset.card_replicate, ResourcePool.ofList, Multiset.coe_card,
    Word.Split.splitTrace, Word.Split.shiftTrace, preparationSeedEvents,
    Word.PowerOfTwo.shiftTrace, scaleBodyEvents, List.length_append, List.length_replicate,
    List.length_cons, List.length_nil] at *
  omega

private lemma floor_exposure_card_le (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : (floorExposureEnvelope model width).card ≤ 30 * width + 83 := by
  have inverse := NumberTheory.Checked.Native.Shared.checkedInverseEnvelope_card_le model width
  have selected : (ResourcePool.ofList (selectedExposureEvents model width true)).card = 11 :=
    rfl
  unfold floorExposureEnvelope
  rw [Multiset.card_add, selected]
  omega

private lemma floor_work_literal_le (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) :
    ResourcePool.weightedCount operationWeight (floorOperationEnvelope model sourceWidth width) ≤
      36 * width + 99 := by
  refine (word_work_le_card _).trans ?_
  have prepare := floor_prepare_card_le model sourceWidth width
  have exposure := floor_exposure_card_le model width
  rw [floorOperationEnvelope, Multiset.card_add]
  omega

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G]

private lemma first_accepted_work_literal : firstAcceptedWorkLimit geometry G = 4 := rfl

private def wordWorkFormula (n t : Nat) : Nat :=
  let k := 4608 * (n + 1)
  let c := Nat.size k
  let bank := 30 + 16 * (n + 1) + (n + 1) * (4 * (n + 1) + 26) +
    ((n + 1) * (n + 1)) * (128 + 40 * (n + 1) + 1)
  let prepare := 2 * (10 + 4 * (n + 1)) + 10 + 2 * bank
  let seed := 1 + 2 * Nat.max (2 * t + 3) (Nat.size (2 * n))
  let controller := 4 + 6 * seed + (2 * n + 1) * (seed + 5) + 5 * k
  4 * (n + 1) + 3 + Nat.max 2
    (controller + (k * (2 * c + 1 + prepare) + (k * (2 * c + 1 + (36 * t + 105)) + 1)))

/-- This cap is expressed solely in the public order and phase widths. -/
lemma native_operation_budget_le_literal :
    nativeOperationBudget geometry G ≤ wordWorkFormula geometry.orderWidth geometry.phaseWidth := by
  unfold wordWorkFormula
  unfold nativeOperationBudget bodyWorkLimit samplingWorkLimit recoveryWorkLimit
    recoveryOperationLimit recoveryAttemptWorkLimit
  rw [slot_comparison_work_literal, first_accepted_work_literal]
  apply Nat.add_le_add_left
  apply Nat.max_le.mpr
  refine ⟨Nat.le_max_left _ _, ?_⟩
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) (Nat.le_max_right _ _)
  refine Nat.add_le_add ?_ (Nat.add_le_add_right ?_ 1)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (owned_preparation_literal_le geometry) _)
  · apply Nat.mul_le_mul_left
    apply Nat.add_le_add_left
    have floor := floor_work_literal_le (geometry.model G) (geometry.orderWidth + 1)
      geometry.phaseWidth
    change floorWorkLimit geometry G ≤ 36 * geometry.phaseWidth + 99 at floor
    omega

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
