/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Trace
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # The actual paid controller reuses its retained and workspace word cells -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines RetryController

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {n t : Nat} (frame : Frame ctx n t)

private structure LocalWordPaths (code : Circuit model ctx ctx) : Prop where
  visits : ∀ (path : code.Path) (visited : RuntimeCtx model.kind),
    visited ∈ code.visitedContexts path → visited = ctx
  serial : ∀ (weight : Resource.Event model → Nat) (path : code.Path),
    code.depth weight path = DepthExpr.costEval weight (code.eventDepth path)

omit [BitWord.Selected model] in
private lemma localWords_seq (first second : Circuit model ctx ctx)
    (left : LocalWordPaths first) (right : LocalWordPaths second) :
    LocalWordPaths (first.seq second) := by
  constructor
  · intro path visited present
    rcases List.mem_append.mp present with before | after
    · exact left.visits path.1 visited before
    · exact right.visits path.2 visited after
  · intro weight path
    exact congrArg₂ Nat.add (left.serial weight path.1) (right.serial weight path.2)

omit [BitWord.Selected model] in
private lemma localWords_ifBit (read : CInputRef ctx .bit)
    (yes no : Circuit model ctx ctx)
    (left : LocalWordPaths yes) (right : LocalWordPaths no) :
    LocalWordPaths (Circuit.ifBit read yes no) := by
  constructor
  · intro path visited present
    cases path with
    | inl path => exact left.visits path visited present
    | inr path => exact right.visits path visited present
  · intro weight path
    cases path with
    | inl path => exact left.serial weight path
    | inr path => exact right.serial weight path

omit [BitWord.Selected model] in
private lemma localWords_iterate (count : Nat) (body : Circuit model ctx ctx)
    (closed : LocalWordPaths body) : LocalWordPaths (Circuit.iterate count body) := by
  constructor
  · intro path visited present
    rcases List.mem_cons.mp present with initial | later
    · exact initial
    · obtain ⟨part, member, inside⟩ := List.mem_flatten.mp later
      obtain ⟨index, rfl⟩ := List.mem_ofFn.mp member
      exact closed.visits (path index) visited inside
  · intro weight path
    exact congrArg (Nat.add 0) (Finset.sum_congr rfl (fun index _ =>
      closed.serial weight (path index)))

omit [BitWord.Selected model] in
private lemma localWords_id : LocalWordPaths (Circuit.id (model := model) ctx) :=
  ⟨fun _ _ found => List.mem_singleton.mp found, fun _ _ => rfl⟩

private lemma localWords_instruction {input output : CShape} (op : ClassicalOp input output
    ctx ctx) : LocalWordPaths (BitWord.instruction (execution := model) op) :=
  ⟨fun _ _ found => List.mem_singleton.mp found, fun _ _ => rfl⟩

private lemma localWords_constant {length : Nat} (destination : CWriteRef ctx
    (.unsignedWord length)) (value : Nat) :
    LocalWordPaths (load (model := model) destination value) := by
  apply localWords_seq _ _ (localWords_instruction _)
  let bits := List.ofFn (ConstantWord.constantBits (Nat.size value) value)
  refine ⟨ConstantWord.constantWord_fold_visited destination bits, ?_⟩
  intro weight path
  rw [Circuit.eventDepth_weightedCost_eq, Circuit.resourcePool, ResourcePool.weightedCount_ofList,
    ConstantWord.constantFold_eventTrace]
  exact ConstantWord.constantFold_depth destination bits weight path

private lemma localWords_prime (prime : Nat) :
    LocalWordPaths (primeRound (model := model) frame prime) := by
  apply localWords_seq _ _ (localWords_constant _ _)
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_ifBit _ _ _ ?_ localWords_id
  exact localWords_seq _ _ (localWords_instruction _)
    (localWords_seq _ _ (localWords_instruction _) (localWords_instruction _))

private lemma localWords_scan : ∀ primes : List Nat,
    LocalWordPaths (scanPrimes (model := model) frame primes) := by
  intro primes
  induction primes with
  | nil => exact localWords_id
  | cons prime tail ih => exact localWords_seq _ _ (localWords_prime frame prime) ih

private lemma localWords_fraction (order : CInputRef ctx (.unsignedWord (n + 1))) :
    LocalWordPaths (fraction (model := model) order frame) := by
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_seq _ _ (localWords_constant _ _)
  exact localWords_seq _ _ (localWords_constant _ _) (localWords_scan frame _)

private lemma localWords_powers :
    LocalWordPaths (powersStart (model := model) frame) := by
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_seq _ _ (localWords_constant _ _)
  apply localWords_seq _ _ (localWords_constant _ _)
  apply localWords_seq _ _ (localWords_constant _ _)
  exact localWords_seq _ _ (localWords_constant _ _) (localWords_instruction _)

private lemma localWords_round :
    LocalWordPaths (retryRound (model := model) frame) := by
  apply localWords_ifBit _ _ _ ?_ localWords_id
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_seq _ _ (localWords_instruction _)
  apply localWords_ifBit _ _ _ ?_ localWords_id
  exact localWords_seq _ _ (localWords_instruction _)
    (localWords_seq _ _ (localWords_instruction _) (localWords_instruction _))

private lemma localWords_calibrate (order : CInputRef ctx (.unsignedWord (n + 1))) :
    LocalWordPaths (into (model := model) order frame) :=
  localWords_seq _ _ (localWords_fraction frame order)
    (localWords_seq _ _ (localWords_powers frame)
      (localWords_iterate _ _ (localWords_round frame)))

/-- Every actual prime scan and charged retry step keeps exactly the surrounding live frame. -/
lemma calibration_resident_le (order : CInputRef ctx (.unsignedWord (n + 1)))
    (path : (into (model := model) order frame).Path) :
    (into (model := model) order frame).peakResidentSpace path ≤ ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  exact ((localWords_calibrate frame order).visits path visited present) ▸ le_rfl

/-- Full native work follows the same serial dependency chain as the actual paid controller. -/
lemma calibration_operations_le (order : CInputRef ctx (.unsignedWord (n + 1)))
    (weight : Resource.Event model → Nat)
    (unit : ∀ coordinate, weight (.classicalOperation coordinate) ≤ 1)
    (path : (into (model := model) order frame).Path) :
    ResourcePool.weightedCount weight ((into (model := model) order frame).resourcePool path) ≤
      operationLimit n t := by
  rw [← Circuit.eventDepth_weightedCost_eq, ← (localWords_calibrate frame order).serial]
  simpa only [Nat.mul_one] using
    into_depth_le (duration := weight) (cost := 1) unit order frame path

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
