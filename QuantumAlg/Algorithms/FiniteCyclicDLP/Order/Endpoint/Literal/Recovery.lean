/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Endpoint.Literal.Events
import all QuantumAlg.Components.Classical.ConstantWord.Trace
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Resources

/-! # Independent native recovery coordinates of the all-order program -/

namespace QuantumAlg.FiniteCyclicDLP.OrderEndpoint

open Execution ClassicalAlgorithms.Modular ClassicalRoutines
open ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G]

private lemma loaderTrace_pool_le {model : ExecutionModel} [BitWord.Selected model]
    (width : Nat) (bits : List Bool) :
    ResourcePool.ofList (ConstantWord.loaderTrace model width bits) ≤
      ResourcePool.scale bits.length (ConstantWord.bitEnvelope model width) := by
  induction bits with
  | nil => exact le_rfl
  | cons bit remaining tail =>
      change ResourcePool.ofList
        (([ConstantWord.shiftEvent model width] ++
          (if bit then [ConstantWord.incrementEvent model width] else [])) ++
          ConstantWord.loaderTrace model width remaining) ≤ _
      rw [ResourcePool.ofList_append, List.length_cons, ResourcePool.scale_succ]
      apply add_le_add _ tail
      cases bit
      · exact le_add_of_nonneg_right
          (zero_le : (0 : ResourcePool model) ≤
            ResourcePool.singleton (ConstantWord.incrementEvent model width))
      · exact le_rfl

private def rawRecoveryWidthBudget (model : ExecutionModel) [BitWord.Selected model]
    (width : Nat) : ResourcePool model :=
  let loader := ConstantWord.envelope model (width + 1)
  (((measuredDecodeEnvelope (model := model) (width + width) +
      ResourcePool.ofList (Word.Split.splitTrace (model := model) width width)) +
    (loader + ResourcePool.ofList (preparationSeedEvents model width))) +
    ((ResourcePool.ofList (scaleBodyEvents (model := model) width) +
      ResourcePool.ofList (scaleBodyEvents (model := model) width)) +
      preparationFinalEnvelope model width)) +
  ((loader +
    ((ResourcePool.ofList [.classicalOperation (BitWord.selectedCoordinate (execution := model)
        (.wordResize width (width + 1)))] +
      NumberTheory.XGCD.Native.rawEnvelope model (width + 1)) +
      NumberTheory.Checked.Native.checkedSelectionEnvelope model width)) +
    ResourcePool.ofList (selectedExposureEvents model width true))

private lemma singleExposureEnvelope_le_width (model : ExecutionModel) [BitWord.Selected model]
    {width : Nat} (spec : ModulusSpec width) :
    singleExposureEnvelope model spec ≤ rawRecoveryWidthBudget model width := by
  have load : ResourcePool.ofList (ConstantWord.loaderTrace model (width + 1)
      (List.ofFn (ConstantWord.constantBits (width + 1) spec.modulus))) ≤
        ConstantWord.envelope model (width + 1) := by
    simpa only [ConstantWord.envelope, List.length_ofFn] using
      loaderTrace_pool_le (model := model) (width + 1)
        (List.ofFn (ConstantWord.constantBits (width + 1) spec.modulus))
  unfold singleExposureEnvelope preparationEnvelope checkedExposureEnvelope
    NumberTheory.Checked.Native.checkedInverseEnvelope rawRecoveryWidthBudget
  exact add_le_add (add_le_add (add_le_add le_rfl (add_le_add load le_rfl)) le_rfl)
    (add_le_add (add_le_add load le_rfl) le_rfl)

/-- Both original modulus loaders pay at most one shift and one increment per supplied bit. -/
def recoveryWidthBudget (P : KnownOrderProblem G) (width count : Nat) :
    ResourcePool (OrderExecution.model P) :=
  let model := OrderExecution.model P
  if P.order = 1 then
    ResourcePool.ofList (ClassicalRoutines.FiniteCyclicDLP.Trivial.Native.zeroEvents model width)
  else
    ResourcePool.scale count
        (rawRecoveryWidthBudget model width +
          (OrderRecovery.Native.powerCheckEnvelope (oracles := OrderOracle.model P) P width +
            ResourcePool.ofList (OrderRecovery.Native.acceptanceEvents (oracles :=
              OrderOracle.model P) P)) +
          FirstAccepted.nativeEnvelope model width) +
      ResourcePool.singleton (.classicalOperation (BitWord.selectedCoordinate
        (execution := model) (.nominalEncoding (.packOption width))))

private lemma recoveryEventBudget_le_width (P : KnownOrderProblem G) :
    recoveryEventBudget P ≤ recoveryWidthBudget P (OrderPreparation.width P) (sampleCount P) := by
  by_cases trivial : P.order = 1
  · simp [recoveryEventBudget, recoveryWidthBudget, trivial]
  · simp only [recoveryEventBudget, recoveryWidthBudget, dite_eq_right trivial,
      ite_eq_right trivial,
      OrderRecovery.Native.recoveryEnvelope, OrderRecovery.Native.attemptEnvelope]
    apply add_le_add _ le_rfl
    apply ResourcePool.le_iff_count.mpr
    intro event
    rw [ResourcePool.count_scale, ResourcePool.count_scale]
    apply Nat.mul_le_mul_left
    exact ResourcePool.le_iff_count.mp
      (add_le_add
        (add_le_add (singleExposureEnvelope_le_width _ (recoverySpec P trivial)) le_rfl) le_rfl)
      event

/-- Every path fits the independent sampling, group-query, recovery and packing allowance. -/
lemma code_pool_le_width (P : KnownOrderProblem G) (path : (code P).Path) :
    (code P).resourcePool path ≤
      (orderedDLPSamplingEvents% (P.order) (OrderOracle.workspaceDimension G) :
        ResourcePool (OrderExecution.model P)) +
        recoveryWidthBudget P (Nat.clog 2 (12 * P.order)) (orderedDLPRepeat% (P.order)) := by
  have recovery : recoveryEventBudget P ≤
      recoveryWidthBudget P (Nat.clog 2 (12 * P.order)) (orderedDLPRepeat% (P.order)) := by
    exact (recoveryEventBudget_le_width P).trans
      (congrArg (recoveryWidthBudget P (OrderPreparation.width P))
        (orderedDLPRepeat_eq P).symm).le
  exact (code_pool_le P path).trans
    (add_le_add (samplingEventBudget_le_literal P) recovery)

end

end QuantumAlg.FiniteCyclicDLP.OrderEndpoint
