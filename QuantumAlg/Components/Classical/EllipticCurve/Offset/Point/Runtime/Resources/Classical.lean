/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Bounds
import all QuantumAlg.Components.Classical.NumberTheory.XGCD.Native.RawEngine.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted
import Mathlib.Tactic.FinCases
import all QuantumAlg.Core.Execution.Time

/-! # The actual paid offset draw has only native classical events -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

noncomputable section

open Execution
open Field.Native.Shared
open ClassicalRoutines.NumberTheory.XGCD.Native
open ClassicalRoutines.NumberTheory.XGCD
open ClassicalRoutines.NumberTheory.Checked.SignedReduction.Native
open ClassicalRoutines.Modular.Reduce.Native
open scoped BigOperators

variable {model : ExecutionModel}

private def OnlyOperations (pool : ResourcePool model) : Prop :=
  ∀ event ∈ pool, ∃ coordinate, event = .classicalOperation coordinate

private lemma operations_add {left right : ResourcePool model}
    (first : OnlyOperations left) (last : OnlyOperations right) : OnlyOperations (left + right) :=
  fun event member => (Multiset.mem_add.mp member).elim (first event) (last event)

private lemma operations_max {left right : ResourcePool model}
    (first : OnlyOperations left) (last : OnlyOperations right) :
    OnlyOperations (ResourcePool.max left right) :=
  fun event member => (Multiset.mem_union.mp member).elim (first event) (last event)

private lemma operations_scale (count : Nat) {pool : ResourcePool model}
    (only : OnlyOperations pool) : OnlyOperations (ResourcePool.scale count pool) := by
  induction count with
  | zero => simp [OnlyOperations]
  | succ count ih =>
    rw [ResourcePool.scale_succ]
    exact operations_add only ih

private lemma operations_sum {ι : Type} [Fintype ι] (part : ι → ResourcePool model)
    (only : ∀ index, OnlyOperations (part index)) : OnlyOperations (∑ index, part index) := by
  intro event member
  obtain ⟨index, _, selected⟩ := Multiset.mem_sum.mp member
  exact only index event selected

private lemma operations_singleton (coordinate : model.ClassicalCoordinate) :
    OnlyOperations (ResourcePool.singleton (.classicalOperation coordinate)) := by
  intro event member
  exact ⟨coordinate, Multiset.eq_of_mem_replicate member⟩

variable [BitWord.Selected model]

private lemma offset_sampler_operations (capacity : Nat) :
    OnlyOperations (OffsetSampler.Native.envelope model capacity) := by
  unfold OffsetSampler.Native.envelope TerminalDecode.envelope TerminalDecode.bitEnvelope
  refine operations_add ?_ (operations_add ?_ (operations_add (operations_scale _
    (operations_add (operations_singleton _) (operations_singleton _))) ?_))
  · simp [OnlyOperations, ResourcePool.ofList, OffsetSampler.Native.prefixEvents]
  · exact operations_singleton _
  · simp [OnlyOperations, ResourcePool.ofList, OffsetSampler.Native.suffixEvents]

private lemma raw_engine_operations (width : Nat) : OnlyOperations (rawEnvelope model width) := by
  unfold rawEnvelope
  refine operations_add ?_ (operations_add (operations_scale _ ?_) ?_)
  · simp [OnlyOperations, ResourcePool.ofList, initializationEvents]
  · simp [OnlyOperations, ResourcePool.ofList, activeEvents, coefficientUpdateEvents]
  · simp [OnlyOperations, ResourcePool.ofList, rawOutputEvents]

private lemma reduction_operations (width : Nat) :
    OnlyOperations (signedReductionEnvelope model width) := by
  unfold signedReductionEnvelope
  refine operations_add (operations_add (operations_add ?_ (operations_max ?_ ?_)) ?_)
    (operations_max ?_ ?_)
  all_goals
    simp [OnlyOperations, ResourcePool.ofList, signClassificationEvents, signedMagnitudeEvents,
      reductionEvents, finalCorrectionEvents, negativeCorrectionEvents]

private lemma coefficient_operations (width : Nat) :
    OnlyOperations (sharedCoefficientEnvelope model width) := by
  unfold sharedCoefficientEnvelope
  refine operations_add ?_ (operations_add (operations_add ?_
    (raw_engine_operations _)) (reduction_operations _))
  all_goals simp [OnlyOperations, ResourcePool.ofList]

private lemma multiply_operations (width : Nat) :
    OnlyOperations (ClassicalRoutines.Modular.NativePower.multiplyEnvelope model width) := by
  unfold ClassicalRoutines.Modular.NativePower.multiplyEnvelope
  repeat' first | apply operations_add | apply operations_singleton

private lemma subtract_operations (width : Nat) :
    OnlyOperations (ResourcePool.ofList (subTrace model width)) := by
  simp [OnlyOperations, ResourcePool.ofList, subTrace, reductionEvents]

private lemma affine_operations (width : Nat) :
    OnlyOperations (Add.Native.Runtime.affineEnvelope model width) := by
  unfold Add.Native.Runtime.affineEnvelope
  apply operations_sum
  intro index
  fin_cases index
  all_goals
    first
    | exact coefficient_operations width
    | exact multiply_operations width
    | exact subtract_operations width
    | simp [OnlyOperations, ResourcePool.ofList, Add.Native.Runtime.affineStageEnvelope]

private lemma doubling_operations (width : Nat) :
    OnlyOperations (Add.Native.Runtime.doublingEnvelope model width) := by
  unfold Add.Native.Runtime.doublingEnvelope
  apply operations_sum
  intro index
  fin_cases index
  all_goals
    first
    | exact affine_operations width
    | exact multiply_operations width
    | simp [OnlyOperations, ResourcePool.ofList, Add.Native.Runtime.doublingStageEnvelope,
        Add.Native.Runtime.doublingCopyTrace, addTrace,
          Field.Native.additionPrefixTrace, reductionEvents]

private lemma generic_operations (width : Nat) :
    OnlyOperations (Add.Native.Runtime.genericEnvelope model width) :=
  operations_add (subtract_operations width) (operations_add (subtract_operations width)
    (affine_operations width))

private lemma addition_arm_operations (width : Nat) (choice : Add.Native.Case) :
    OnlyOperations (Add.Native.Runtime.additionArmEnvelope model width choice) := by
  cases choice with
  | leftInfinity =>
    simp [OnlyOperations, ResourcePool.ofList, Add.Native.Runtime.additionArmEnvelope]
  | rightInfinity =>
    simp [OnlyOperations, ResourcePool.ofList, Add.Native.Runtime.additionArmEnvelope]
  | vertical =>
    simp [OnlyOperations, ResourcePool.ofList, Add.Native.Runtime.additionArmEnvelope,
      Add.Native.infinityTrace]
  | doubling => exact doubling_operations width
  | generic => exact generic_operations width

private lemma addition_operations (width : Nat) :
    OnlyOperations (Add.Native.Runtime.additionEnvelope model width) := by
  unfold Add.Native.Runtime.additionEnvelope Add.Native.Runtime.additionBranchEnvelope
    Add.Native.Runtime.caseMaximum
  apply operations_add
  · simp [OnlyOperations, ResourcePool.ofList, Add.Native.classifierTrace]
  · repeat' first | apply operations_max | exact addition_arm_operations _ _

private lemma scalar_operations (width capacity : Nat) :
    OnlyOperations (ScalarMul.Native.Runtime.Input.envelope model width capacity) := by
  unfold ScalarMul.Native.Runtime.Input.envelope ScalarMul.Native.Runtime.scalarEnvelope
  refine operations_add (operations_singleton _) (operations_add ?_
    (operations_scale _ (operations_add (addition_operations _) (addition_operations _))))
  simp [OnlyOperations, ResourcePool.ofList, Add.Native.infinityTrace]

private lemma offset_operations (width capacity : Nat) :
    OnlyOperations (envelope model width capacity) := by
  unfold envelope
  exact operations_add (offset_sampler_operations capacity)
    (operations_add (scalar_operations width capacity) (operations_singleton _))

variable {ctx : RuntimeCtx model.kind} {width capacity : Nat}
  (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
  (output : CWriteRef ctx (PointEquality.RawPointShape width))

/-- All nonclassical projections vanish on the actual paid draw's complete path. -/
lemma into_count_zero (event : Resource.Event model)
    (nonclassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (into (model := model) input output).Path) :
    ResourcePool.count event ((into (model := model) input output).resourcePool path) = 0 := by
  apply Multiset.count_eq_zero.mpr
  intro member
  obtain ⟨coordinate, equation⟩ := offset_operations width capacity event
    (Multiset.mem_of_le (into_pool_le input output path) member)
  exact nonclassical coordinate equation

/-- The same actual sampler, scalar fold, and unpack contribute zero quantum time. -/
lemma into_quantumTime_zero (path : (into (model := model) input output).Path) :
    (into (model := model) input output).quantumTime path = 0 := by
  apply Nat.eq_zero_of_le_zero
  have bound := Circuit.depth_le_weightedCount_of_pool_le _ Resource.Event.quantumDuration
    (envelope model width capacity) path (into_pool_le input output path)
  have zero := ResourcePool.weightedCount_eq_zero_of_mem Resource.Event.quantumDuration
    (envelope model width capacity) (fun event member => by
      obtain ⟨coordinate, rfl⟩ := offset_operations width capacity event member
      exact Resource.Event.quantumDuration_classicalOperation coordinate)
  exact bound.trans_eq zero

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
