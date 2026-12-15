/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Size.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Base.Accounting.ClassicalWeight

/-!
# Constructor evidence for the complete stored size-extraction syntax

This local proof relation counts only the actual identity, classical leaf,
sequence, fixed-bit branch and lexical-workspace constructors used here.
Every stored branch is counted. There is no case assigning zero to an
unsupported constructor and no global execution-budget field is introduced.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size

/-- Exact constructor counts for this explicitly admitted classical syntax fragment. -/
inductive SyntaxNodes {model : ExecutionModel} :
    {pre post : RuntimeCtx model.kind} → Circuit model pre post → Nat → Prop where
  | identity (ctx : RuntimeCtx model.kind) : SyntaxNodes (.id ctx) 1
  | native {ctx : RuntimeCtx model.kind}
      (application : model.classicalOperations.Application ctx) :
      SyntaxNodes (.classical application) 1
  | sequence {pre mid post : RuntimeCtx model.kind}
      {first : Circuit model pre mid} {second : Circuit model mid post}
      {firstCount secondCount : Nat} (firstNodes : SyntaxNodes first firstCount)
      (secondNodes : SyntaxNodes second secondCount) :
      SyntaxNodes (.seq first second) (1 + firstCount + secondCount)
  | conditional {pre post : RuntimeCtx model.kind} (input : CInputRef pre .bit)
      {whenTrue whenFalse : Circuit model pre post} {trueCount falseCount : Nat}
      (trueNodes : SyntaxNodes whenTrue trueCount) (falseNodes : SyntaxNodes whenFalse falseCount) :
      SyntaxNodes (.ifBit input whenTrue whenFalse) (1 + trueCount + falseCount)
  | workspace (ctx : RuntimeCtx model.kind) (key : StorageKey) (shape : CShape)
      (fresh : key ∉ ctx.keys)
      {body : Circuit model (ctx.addWorkspace key shape fresh) (ctx.addWorkspace key shape fresh)}
      {bodyCount : Nat} (bodyNodes : SyntaxNodes body bodyCount) :
      SyntaxNodes (.workspace ctx key shape fresh body) (1 + bodyCount)

lemma syntax_positive {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {code : Circuit model pre post} {count : Nat} (nodes : SyntaxNodes code count) : 0 < count := by
  cases nodes <;> omega

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

lemma instruction_syntax {input output : CShape} (op : ClassicalOp input output ctx ctx) :
    SyntaxNodes (BitWord.instruction (execution := model) op) 1 :=
  SyntaxNodes.native (BitWord.selectedApplication (execution := model) op)

lemma literal_append_syntax {width : Nat} (output : CWriteRef ctx (.unsignedWord width))
    (bit : Bool) : SyntaxNodes (ConstantWord.append (model := model) output bit) 3 := by
  cases bit with
  | false =>
      exact SyntaxNodes.sequence (instruction_syntax (ConstantWord.shiftOp output))
        (SyntaxNodes.identity ctx)
  | true =>
      exact SyntaxNodes.sequence (instruction_syntax (ConstantWord.shiftOp output))
        (instruction_syntax (ConstantWord.incrementOp output))

lemma literal_fold_syntax {width : Nat} (output : CWriteRef ctx (.unsignedWord width))
    (bits : List Bool) :
    SyntaxNodes (ConstantWord.fold (model := model) output bits) (4 * bits.length + 1) := by
  induction bits with
  | nil => exact SyntaxNodes.identity ctx
  | cons bit rest ih =>
      have actual := SyntaxNodes.sequence (literal_append_syntax output bit) ih
      convert actual using 1 <;> first | rfl |
        (simp only [List.length_cons, Nat.mul_add, Nat.mul_one]; omega)

lemma literal_syntax {width : Nat} (output : CWriteRef ctx (.unsignedWord width))
    (constant : Nat) :
    SyntaxNodes (ConstantWord.circuit (model := model) output constant) (4 * width + 1) := by
  simpa only [ConstantWord.circuit, List.length_ofFn] using
    literal_fold_syntax output (List.ofFn (ConstantWord.constantBits width constant))

lemma predicate_syntax (found flag : CWriteRef ctx .bit) :
    SyntaxNodes (predicate (model := model) found flag) 5 :=
  SyntaxNodes.sequence (instruction_syntax (invertFoundOp found))
    (SyntaxNodes.sequence (instruction_syntax (eligibleOp found flag))
      (instruction_syntax (invertFoundOp found)))

lemma selected_syntax (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) :
    SyntaxNodes (selected (model := model) capacity tag found flag position)
      (4 * tagWidth capacity + 3) := by
  have actual := SyntaxNodes.sequence
    (literal_syntax tag (wordWidth capacity - position.val))
    (instruction_syntax (markOp found flag))
  convert actual using 1 <;> first | rfl | omega

lemma conditional_syntax (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) :
    SyntaxNodes (conditional (model := model) capacity tag found flag position)
      (4 * tagWidth capacity + 5) := by
  have actual := SyntaxNodes.conditional (readBit flag)
    (selected_syntax capacity tag found flag position) (SyntaxNodes.identity ctx)
  convert actual using 1 <;> first | rfl | omega

lemma round_syntax (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity)) :
    SyntaxNodes (round (model := model) capacity input tag found flag position)
      (4 * tagWidth capacity + 13) := by
  have actual := SyntaxNodes.sequence (instruction_syntax (copyOp capacity input flag position))
    (SyntaxNodes.sequence (predicate_syntax found flag)
      (conditional_syntax capacity tag found flag position))
  convert actual using 1 <;> first | rfl | omega

lemma fold_syntax (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (positions : List (Fin (wordWidth capacity))) :
    SyntaxNodes (fold (model := model) capacity input tag found flag positions)
      (1 + positions.length * (4 * tagWidth capacity + 14)) := by
  induction positions with
  | nil =>
      simpa only [fold, List.length_nil, Nat.zero_mul, Nat.add_zero] using
        (SyntaxNodes.identity (model := model) ctx)
  | cons position rest ih =>
      have actual := SyntaxNodes.sequence (round_syntax capacity input tag found flag position) ih
      convert actual using 1 <;> first | rfl |
        (simp only [List.length_cons, Nat.succ_mul]; omega)

lemma cleanup_syntax (found flag : CWriteRef ctx .bit) :
    SyntaxNodes (cleanup (model := model) found flag) 3 :=
  SyntaxNodes.sequence (instruction_syntax (clearBitOp found))
    (instruction_syntax (clearBitOp flag))

/-- This counts every literal tag arm, including arms unreachable from a particular Store. -/
lemma circuit_syntax (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit) :
    SyntaxNodes (circuit (model := model) capacity input tag found flag)
      (9 + wordWidth capacity * (4 * tagWidth capacity + 14)) := by
  have actual := SyntaxNodes.sequence (instruction_syntax (clearWordOp tag))
    (SyntaxNodes.sequence (instruction_syntax (clearBitOp found))
      (SyntaxNodes.sequence
        (fold_syntax capacity input tag found flag (List.finRange (wordWidth capacity)))
        (cleanup_syntax found flag)))
  convert actual using 1 <;> first | rfl |
    (simp only [List.length_finRange]; omega)


private abbrev cost (code : Circuit model ctx ctx) (path : code.Path) : Nat :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight (code.resourcePool path)

private lemma instruction_cost {input output : CShape} (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    cost (BitWord.instruction (execution := model) op) path = 1 := by
  simp only [cost, Circuit.resourcePool, BitWord.bitWord_instruction_eventTrace,
    ResourcePool.ofList_cons, ResourcePool.ofList_nil, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_singleton, ResourcePool.weightedCount_zero,
    Resource.Event.classicalOperationWeight, Nat.one_mul, Nat.add_zero]

omit [BitWord.Selected model] in
private lemma sequence_cost (first second : Circuit model ctx ctx)
    (path : (first.seq second).Path) :
    cost (first.seq second) path = cost first path.1 + cost second path.2 := by
  change ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (ResourcePool.ofList (first.eventTrace path.1 ++ second.eventTrace path.2)) = _
  rw [ResourcePool.ofList_append, ResourcePool.weightedCount_add]
  rfl

private lemma literal_cost {width : Nat} (output : CWriteRef ctx (.unsignedWord width))
    (constant : Nat) (path : (ConstantWord.circuit (model := model) output constant).Path) :
    cost (ConstantWord.circuit (model := model) output constant) path ≤ 2 * width := by
  have actual := ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (ConstantWord.constantWord_pool_le (model := model) output constant path)
  calc
    _ ≤ width * (1 + 1) := by
      simpa only [cost, ConstantWord.envelope, ResourcePool.scale,
        ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_add,
        ConstantWord.bitEnvelope, ConstantWord.shiftEvent, ConstantWord.incrementEvent,
        ResourcePool.weightedCount_singleton, Resource.Event.classicalOperationWeight,
        Nat.one_mul, Nat.mul_one, Nat.nsmul_eq_mul] using actual
    _ = 2 * width := Nat.mul_comm width 2

lemma predicate_cost (found flag : CWriteRef ctx .bit)
    (path : (predicate (model := model) found flag).Path) :
    cost (predicate (model := model) found flag) path = 3 := by
  unfold predicate at path ⊢
  rw [sequence_cost, sequence_cost, instruction_cost, instruction_cost, instruction_cost]

lemma selected_cost (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity))
    (path : (selected (model := model) capacity tag found flag position).Path) :
    cost (selected (model := model) capacity tag found flag position) path ≤
      2 * tagWidth capacity + 1 := by
  unfold selected at path ⊢
  rw [sequence_cost, instruction_cost]
  exact Nat.add_le_add_right (literal_cost tag _ path.1) 1

lemma conditional_cost (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity))
    (path : (conditional (model := model) capacity tag found flag position).Path) :
    cost (conditional (model := model) capacity tag found flag position) path ≤
      2 * tagWidth capacity + 1 := by
  cases path with
  | inl child => exact selected_cost capacity tag found flag position child
  | inr child => exact Nat.zero_le _

lemma round_cost (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity))
    (path : (round (model := model) capacity input tag found flag position).Path) :
    cost (round (model := model) capacity input tag found flag position) path ≤
      2 * tagWidth capacity + 5 := by
  unfold round at path ⊢
  rw [sequence_cost, sequence_cost, instruction_cost, predicate_cost]
  have actual := conditional_cost capacity tag found flag position path.2.2
  omega

lemma fold_cost (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (positions : List (Fin (wordWidth capacity))) :
    ∀ path : (fold (model := model) capacity input tag found flag positions).Path,
      cost (fold (model := model) capacity input tag found flag positions) path ≤
        positions.length * (2 * tagWidth capacity + 5) := by
  induction positions with
  | nil =>
      intro path
      simp only [List.length_nil, Nat.zero_mul]
      change ResourcePool.weightedCount Resource.Event.classicalOperationWeight 0 ≤ 0
      rw [ResourcePool.weightedCount_zero]
  | cons position rest ih =>
      intro path
      change ((round (model := model) capacity input tag found flag position).seq
        (fold capacity input tag found flag rest)).Path at path
      change cost ((round (model := model) capacity input tag found flag position).seq
        (fold capacity input tag found flag rest)) path ≤ _
      rw [sequence_cost]
      have first := round_cost capacity input tag found flag position path.1
      have second := ih path.2
      rw [List.length_cons, Nat.succ_mul rest.length (2 * tagWidth capacity + 5)]
      omega

lemma cleanup_cost (found flag : CWriteRef ctx .bit)
    (path : (cleanup (model := model) found flag).Path) :
    cost (cleanup (model := model) found flag) path = 2 := by
  unfold cleanup at path ⊢
  rw [sequence_cost, instruction_cost, instruction_cost]

/-- This safe bound charges every syntactic arm, including unreachable repeated first-one arms. -/
lemma circuit_classical_weight (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input tag found flag).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((circuit (model := model) capacity input tag found flag).resourcePool path) ≤
      4 * wordWidth capacity + 4 + wordWidth capacity * (2 * tagWidth capacity + 1) := by
  change cost (circuit (model := model) capacity input tag found flag) path ≤ _
  unfold circuit at path ⊢
  rw [sequence_cost, sequence_cost, sequence_cost,
    instruction_cost, instruction_cost, cleanup_cost]
  have actual := fold_cost capacity input tag found flag
    (List.finRange (wordWidth capacity)) path.2.2.1
  simp only [List.length_finRange, Nat.mul_add] at actual ⊢
  have widthEquation : wordWidth capacity = capacity + 1 := rfl
  omega

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size
