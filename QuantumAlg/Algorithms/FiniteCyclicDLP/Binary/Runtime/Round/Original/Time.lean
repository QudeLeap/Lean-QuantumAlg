/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Time
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Endpoint.Specification
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Depth
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Selection.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Resources

/-! # The original endpoint time allowance covers the paid preparation chronology -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

private lemma raw_unit_work_le {model : ExecutionModel} [BitWord.Selected model] (width : Nat) :
    12 * width ≤ NumberTheory.XGCD.Native.rawDepthLimit (model := model) width (fun _ => 1) := by
  have loop : 6 ≤ ((NumberTheory.XGCD.Native.activeEvents model width).map (fun _ => 1)).sum := by
    unfold NumberTheory.XGCD.Native.activeEvents
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  have n := Nat.mul_le_mul_left (ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel width) loop
  rw [ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel] at n
  unfold NumberTheory.XGCD.Native.rawDepthLimit
  rw [ClassicalAlgorithms.NumberTheory.Euclid.gcdFuel]
  omega

private lemma single_recovery_work_le {model : ExecutionModel} [BitWord.Selected model]
    {width : Nat} (spec : ClassicalAlgorithms.Modular.ModulusSpec width) :
    10 * width + 1 ≤
      ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native.singleExposureDepthLimit
        (model := model) spec (fun _ => 1) := by
  have raw := raw_unit_work_le (model := model) (width + 1)
  unfold ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native.singleExposureDepthLimit
    ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native.checkedExposureDepthLimit
    NumberTheory.Checked.Native.checkedInverseDepthLimit
  omega

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

local notation "t" => OrderPreparation.width source
local notation "n" => Binary.groupWidth source
local notation "k" => BinaryEndpoint.sampleCount source

private lemma recovery_original_unit_lower (nontrivial : source.order ≠ 1) :
    k * (10 * t + 1) ≤ BinaryEndpoint.recoveryDepthLimit source (fun _ => 1) := by
  let oracles := Binary.Oracle.model source
  let model := OrderRecovery.Native.recoveryModel source oracles
  let spec := BinaryEndpoint.recoverySpec source nontrivial
  have dominated : 10 * t + 1 ≤
      OrderRecovery.Native.attemptDepthLimit (oracles := oracles) source spec (fun _ => 1) := by
    have raw := single_recovery_work_le (model := model) spec
    exact raw.trans (Nat.le_add_right _ _)
  unfold BinaryEndpoint.recoveryDepthLimit
  rw [dite_eq_right nontrivial]
  unfold OrderRecovery.Native.recoveryDepthLimit
  exact (Nat.mul_le_mul_left k (dominated.trans (Nat.le_add_right _ _))).trans
    (Nat.le_add_right _ _)

/-- With no extra quantum work outside sampling, the total actual selected rounds fit the original
complete-run time claim. The previous verification allowance absorbs the paid preparation time. -/
lemma selected_rounds_original_time_le (nontrivial : source.order ≠ 1) (fits : n + 1 ≤ t)
    (used : Nat) (bounded : used ≤ k) :
    1 + used * (10 * (n + 1) + 1 + 1 + fourierTimeLimit t + (t + t) +
      2 * (2 * t + n)) ≤ BinaryEndpoint.quantumTimeLimit source := by
  have recovery := recovery_original_unit_lower source nontrivial
  let base := 1 + fourierTimeLimit t + (t + t) + 2 * (2 * t + n)
  have round : base ≤ Reusable.roundUnitDepth source
      (OrderExecution.canonicalExpansion source) := by
    simp only [base, fourierTimeLimit, Reusable.roundUnitDepth, Reusable.sampleWidth,
      Reusable.bankWidth, two_mul, Nat.add_assoc]
    exact Nat.le_add_left _ _
  have perRound : 10 * (n + 1) + 1 + base ≤
      Reusable.roundUnitDepth source (OrderExecution.canonicalExpansion source) +
        (10 * t + 1) := by
    have prep := Nat.mul_le_mul_left 10 fits
    omega
  unfold BinaryEndpoint.quantumTimeLimit BinaryEndpoint.depthLimit Reusable.unitDepth
  have terms := (Nat.mul_le_mul_right _ bounded).trans (Nat.mul_le_mul_left k perRound)
  have combined := terms.trans_eq (Nat.mul_add k
    (Reusable.roundUnitDepth source (OrderExecution.canonicalExpansion source)) (10 * t + 1))
  change 1 + used * (10 * (n + 1) + 1 + 1 + fourierTimeLimit t + (t + t) +
    2 * (2 * t + n)) ≤ _
  have assoc : 10 * (n + 1) + 1 + 1 + fourierTimeLimit t + (t + t) +
      2 * (2 * t + n) = 10 * (n + 1) + 1 + base := by
    dsimp only [base]
    omega
  rw [assoc]
  simpa only [Nat.add_assoc] using
    Nat.add_le_add_left (combined.trans (Nat.add_le_add_left recovery _)) 1

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
