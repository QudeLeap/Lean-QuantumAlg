/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Clog.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Actual live storage of runtime ceiling-logarithm computation

The input word, result word, threshold word and comparison bit are real cells
in the caller context. The circuit never replaces that context with a detached
empty footprint. Resident and auxiliary peaks equal the complete caller pools,
including arbitrary unrelated storage and any present quantum systems.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Clog

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Either fixed Boolean arm visits the complete original caller context. -/
lemma runtimeClog_conditional_visited (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (path : (conditional (model := model) output flag).Path) :
    (conditional (model := model) output flag).visitedContexts path = [ctx] := by
  cases path <;> rfl

/-- The comparison and its selected arm each retain the same live context. -/
lemma runtimeClog_compare_visited (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (path : (compareAndIncrement (model := model) input threshold output flag).Path) :
    (compareAndIncrement (model := model) input threshold output flag).visitedContexts path =
      [ctx, ctx] := by
  change [ctx] ++ (conditional (model := model) output flag).visitedContexts path.2 = _
  rw [runtimeClog_conditional_visited]
  rfl

/-- All actual contexts of a threshold round are the complete caller context. -/
lemma runtimeClog_round_visited (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) (path : (round (model := model) input threshold output flag exponent).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (round (model := model) input threshold output flag exponent).visitedContexts path) :
    visited = ctx := by
  change visited ∈
    (ConstantWord.circuit (model := model) threshold (2 ^ exponent)).visitedContexts path.1 ++
      (compareAndIncrement (model := model) input threshold output flag).visitedContexts path.2
        at present
  rcases List.mem_append.mp present with first | last
  · exact ConstantWord.constantWord_fold_visited threshold _ path.1 visited first
  · rw [runtimeClog_compare_visited] at last
    simpa only [List.mem_cons, List.not_mem_nil, or_false, or_self] using last

/-- Every stored threshold round preserves that complete context. -/
lemma runtimeClog_fold_visited (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponents : List Nat) : ∀ path : (fold (model := model) input threshold output flag
      exponents).Path, ∀ visited : RuntimeCtx model.kind,
    visited ∈ (fold (model := model) input threshold output flag exponents).visitedContexts path →
      visited = ctx := by
  induction exponents with
  | nil => intro path visited present; exact List.mem_singleton.mp present
  | cons exponent rest ih =>
      intro path visited present
      change visited ∈
        (round (model := model) input threshold output flag exponent).visitedContexts path.1 ++
          (fold (model := model) input threshold output flag rest).visitedContexts path.2 at present
      rcases List.mem_append.mp present with first | last
      · exact runtimeClog_round_visited input threshold output flag exponent path.1 visited first
      · exact ih path.2 visited last

/-- Initializing the result and every threshold round retain the same real live storage. -/
lemma runtimeClog_circuit_visited (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input threshold output flag).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈
      (circuit (model := model) capacity input threshold output flag).visitedContexts path) :
    visited = ctx := by
  change visited ∈ (ConstantWord.circuit (model := model) output 0).visitedContexts path.1 ++
    (fold (model := model) input threshold output flag
      (List.range (capacity + 1))).visitedContexts path.2 at present
  rcases List.mem_append.mp present with first | last
  · exact ConstantWord.constantWord_fold_visited output _ path.1 visited first
  · exact runtimeClog_fold_visited input threshold output flag _ path.2 visited last

/-- Resident space is exactly the complete caller pool, not zero extra arithmetic storage. -/
lemma runtimeClog_circuit_resident (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input threshold output flag).Path) :
    (circuit (model := model) capacity input threshold output flag).peakResidentSpace path =
      ctx.residentSpace := by
  apply le_antisymm
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visited present
    exact (runtimeClog_circuit_visited capacity input threshold output flag path visited present)
      ▸ le_rfl
  · exact Circuit.input_residentSpace_le_peak _ path

/-- Auxiliary roles are charged on the same complete caller context. -/
lemma runtimeClog_circuit_auxiliary (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input threshold output flag).Path) :
    (circuit (model := model) capacity input threshold output flag).peakAuxiliarySpace path =
      ctx.auxiliarySpace := by
  apply le_antisymm
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro visited present
    exact (runtimeClog_circuit_visited capacity input threshold output flag path visited present)
      ▸ le_rfl
  · exact Circuit.input_auxiliarySpace_le_peak _ path

/-- The actual live caller's classical bits remain charged even on a zero-valued input. -/
lemma runtimeClog_circuit_classicalBits (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input threshold output flag).Path) :
    (circuit (model := model) capacity input threshold output flag).peakResidentSpace path
      .classicalBits = ctx.residentSpace .classicalBits :=
  congrArg (fun pool => pool .classicalBits)
    (runtimeClog_circuit_resident capacity input threshold output flag path)

end

end QuantumAlg.ClassicalRoutines.BitWidth.Clog
