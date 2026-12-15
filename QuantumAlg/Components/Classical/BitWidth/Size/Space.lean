/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Size.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Complete caller storage of the paid binary-size extractor

All supplied source, output and scratch cells are real live caller storage.
No scalar or quantum complement is replaced with an empty context. The
separate lexical wrapper must actually allocate its own auxiliary cells.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Size

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

lemma predicate_visited (found flag : CWriteRef ctx .bit)
    (path : (predicate (model := model) found flag).Path) :
    (predicate (model := model) found flag).visitedContexts path = [ctx, ctx, ctx] := rfl

lemma selected_visited (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity))
    (path : (selected (model := model) capacity tag found flag position).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (selected (model := model) capacity tag found flag position).visitedContexts path) :
    visited = ctx := by
  change visited ∈
    (ConstantWord.circuit (model := model) tag
      (wordWidth capacity - position.val)).visitedContexts path.1 ++ [ctx] at present
  rcases List.mem_append.mp present with first | last
  · exact ConstantWord.constantWord_fold_visited tag _ path.1 visited first
  · simpa only [List.mem_singleton] using last

lemma conditional_visited (capacity : Nat)
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity))
    (path : (conditional (model := model) capacity tag found flag position).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (conditional (model := model) capacity tag found flag position).visitedContexts path) :
    visited = ctx := by
  cases path with
  | inl child => exact selected_visited capacity tag found flag position child visited present
  | inr child =>
      change visited ∈ [ctx] at present
      exact List.mem_singleton.mp present

lemma round_visited (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (position : Fin (wordWidth capacity))
    (path : (round (model := model) capacity input tag found flag position).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (round (model := model) capacity input tag found flag position).visitedContexts path) :
    visited = ctx := by
  change visited ∈ [ctx] ++
    ((predicate (model := model) found flag).visitedContexts path.2.1 ++
      (conditional capacity tag found flag position).visitedContexts path.2.2) at present
  rcases List.mem_append.mp present with first | last
  · simpa only [List.mem_singleton] using first
  · rcases List.mem_append.mp last with before | after
    · rw [predicate_visited] at before
      simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using before
    · exact conditional_visited capacity tag found flag position path.2.2 visited after

lemma fold_visited (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (positions : List (Fin (wordWidth capacity))) :
    ∀ path : (fold (model := model) capacity input tag found flag positions).Path,
      ∀ visited : RuntimeCtx model.kind,
      visited ∈
        (fold (model := model) capacity input tag found flag positions).visitedContexts path →
        visited = ctx := by
  induction positions with
  | nil => intro path visited present; exact List.mem_singleton.mp present
  | cons position rest ih =>
      intro path visited present
      change visited ∈
        (round (model := model) capacity input tag found flag position).visitedContexts path.1 ++
          (fold capacity input tag found flag rest).visitedContexts path.2 at present
      rcases List.mem_append.mp present with first | last
      · exact round_visited capacity input tag found flag position path.1 visited first
      · exact ih path.2 visited last

lemma cleanup_visited (found flag : CWriteRef ctx .bit)
    (path : (cleanup (model := model) found flag).Path) :
    (cleanup (model := model) found flag).visitedContexts path = [ctx, ctx] := rfl

lemma circuit_visited (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input tag found flag).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (circuit (model := model) capacity input tag found flag).visitedContexts path) :
    visited = ctx := by
  change visited ∈ [ctx] ++ ([ctx] ++
    ((fold (model := model) capacity input tag found flag
      (List.finRange (wordWidth capacity))).visitedContexts path.2.2.1 ++
      (cleanup found flag).visitedContexts path.2.2.2)) at present
  rcases List.mem_append.mp present with first | last
  · simpa only [List.mem_singleton] using first
  · rcases List.mem_append.mp last with second | rest
    · simpa only [List.mem_singleton] using second
    · rcases List.mem_append.mp rest with rounds | tail
      · exact fold_visited capacity input tag found flag _ path.2.2.1 visited rounds
      · rw [cleanup_visited] at tail
        simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using tail

lemma circuit_resident (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input tag found flag).Path) :
    (circuit (model := model) capacity input tag found flag).peakResidentSpace path =
      ctx.residentSpace := by
  apply le_antisymm
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visited present
    exact (circuit_visited capacity input tag found flag path visited present) ▸ le_rfl
  · exact Circuit.input_residentSpace_le_peak _ path

lemma circuit_auxiliary (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (wordWidth capacity)))
    (tag : CWriteRef ctx (.unsignedWord (tagWidth capacity))) (found flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input tag found flag).Path) :
    (circuit (model := model) capacity input tag found flag).peakAuxiliarySpace path =
      ctx.auxiliarySpace := by
  apply le_antisymm
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro visited present
    exact (circuit_visited capacity input tag found flag path visited present) ▸ le_rfl
  · exact Circuit.input_auxiliarySpace_le_peak _ path

end

end QuantumAlg.ClassicalRoutines.BitWidth.Size
