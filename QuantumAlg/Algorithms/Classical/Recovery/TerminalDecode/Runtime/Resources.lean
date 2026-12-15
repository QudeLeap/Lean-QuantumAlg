/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Program
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Program
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Base.Accounting.Space

/-! # All-path resources of the actual decoder and both stored folds -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode.Runtime

open ClassicalAlgorithms.TerminalDecode
open ClassicalRoutines.TerminalDecode

noncomputable section

private lemma arm_events (width : Nat) (order : BitOrder) (path : (arm width order).Path) :
    (arm width order).resourcePool path ≤ envelope (model := model) width :=
  terminalDecode_intoFromBitRefs_pool_le (model := model) (ctx := Post width) order
    (fun index => .bitsGet (retainedSource width) index) (output width) path

/-- The retained allocation and stored-order selection add no operation coordinate. -/
lemma events_le (width : Nat) (path : (code width).Path) :
    (code width).resourcePool path ≤ ResourcePool.scale width
      (ResourcePool.singleton (model := .classical BitWord.model .empty)
          (.classicalOperation (.wordUnary .shiftLeft width)) +
        ResourcePool.singleton (model := .classical BitWord.model .empty)
            (.classicalOperation (.wordUnary .increment width))) := by
  rcases path with ⟨_, choice⟩
  cases choice with
  | inl path => exact arm_events width .bigEndian path
  | inr path => exact arm_events width .littleEndian path

private lemma arm_visited (width : Nat) (order : BitOrder) (path : (arm width order).Path)
    (ctx : RuntimeCtx .classical) (present : ctx ∈ (arm width order).visitedContexts path) :
    ctx = Post width :=
  terminalDecode_fold_visited (model := model) (ctx := Post width) (output width)
    (List.ofFn fun index => .bitsGet (retainedSource width) (sourceIndex order index))
    path ctx present

private lemma visited_context (width : Nat) (path : (code width).Path)
    (ctx : RuntimeCtx .classical) (present : ctx ∈ (code width).visitedContexts path) :
    ctx = Pre width ∨ ctx = Post width := by
  change ctx ∈ List.append (α := RuntimeCtx model.kind) [Pre width, Post width]
    ((route width).visitedContexts path.2) at present
  rcases List.mem_append.mp present with allocated | decoded
  · simpa only [List.mem_cons, List.not_mem_nil, or_false] using allocated
  · right
    generalize h : path.2 = selected at decoded
    cases selected with
    | inl child => exact arm_visited width .bigEndian child ctx decoded
    | inr child => exact arm_visited width .littleEndian child ctx decoded

/-- Resident storage includes the additional actual bit and one retained result word. -/
lemma resident_le (width : Nat) (path : (code width).Path) :
    (code width).peakResidentSpace path ≤ SpacePool.ofCounts [(.classicalBits, 2 * width + 1)] := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro ctx present axis
  cases axis
  rcases visited_context width path ctx present with same | same
  · subst ctx
    change width + 1 ≤ 2 * width + 1
    omega
  · subst ctx
    change width + (width + 1) ≤ 2 * width + 1
    omega

/-- Only the retained result word is auxiliary storage. -/
lemma auxiliary_le (width : Nat) (path : (code width).Path) :
    (code width).peakAuxiliarySpace path ≤ SpacePool.ofCounts [(.classicalBits, width)] := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro ctx present axis
  cases axis
  rcases visited_context width path ctx present with same | same
  · subst ctx
    change 0 ≤ width
    exact Nat.zero_le width
  · subst ctx
    change width ≤ width
    exact le_rfl

/-- Count the one retention, the conditional, and all nodes of both stored decoders. -/
lemma stored_size (width : Nat) : (code width).size = 12 * width + 5 := by
  have allocation : (retain width).size = 1 := rfl
  simp only [code, Circuit.circuit_seq_size, allocation, route, Circuit.circuit_ifBit_size,
    arm, into_size]
  omega

end

end QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode.Runtime
