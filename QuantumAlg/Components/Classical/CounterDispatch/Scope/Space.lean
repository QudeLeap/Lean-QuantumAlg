/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Scope.Laws
import all QuantumAlg.Core.Execution.Circuit.Allocation
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Core.Execution.Composition.Resources

/-!
# Actual live classical controls around the unchanged complete payload

Size extraction uses tag plus two bits, then pops those bits. The fixed
counter child uses tag plus counter plus test. The complete original caller
remains resident on every axis; no quantum bank is hidden or released.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Scope

open Execution

lemma frame_resident {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    (Frame.context ctx width).residentSpace =
      SpacePool.ofShape .bit + (SpacePool.ofShape (.unsignedWord width) +
        (SpacePool.ofShape (.unsignedWord width) + ctx.residentSpace)) := by
  rw [Frame.context, RuntimeCtx.residentSpace_addWorkspace,
    Frame.counterCtx, RuntimeCtx.residentSpace_addWorkspace,
    Frame.tagCtx, RuntimeCtx.residentSpace_addWorkspace]

lemma frame_auxiliary {kind : ProblemKind} (ctx : RuntimeCtx kind) (width : Nat) :
    (Frame.context ctx width).auxiliarySpace =
      SpacePool.ofShape .bit + (SpacePool.ofShape (.unsignedWord width) +
        (SpacePool.ofShape (.unsignedWord width) + ctx.auxiliarySpace)) := by
  rw [Frame.context, RuntimeCtx.auxiliarySpace_addWorkspace,
    Frame.counterCtx, RuntimeCtx.auxiliarySpace_addWorkspace,
    Frame.tagCtx, RuntimeCtx.auxiliarySpace_addWorkspace]

lemma bit_space_le_word {kind : ProblemKind} (width : Nat) (positive : 0 < width) :
    (SpacePool.ofShape .bit : SpacePool kind) ≤ SpacePool.ofShape (.unsignedWord width) := by
  intro axis
  cases axis <;> simp only [SpacePool.ofShape, CShape.bitWidth] <;> omega

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

lemma inner_resident (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (inner capacity arms).Path) :
    (inner capacity arms).peakResidentSpace path =
      (Frame.context ctx (controlWidth capacity)).residentSpace :=
  Circuit.fixed_peakResidentSpace (inner capacity arms) path

lemma inner_auxiliary (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (inner capacity arms).Path) :
    (inner capacity arms).peakAuxiliarySpace path =
      (Frame.context ctx (controlWidth capacity)).auxiliarySpace :=
  Circuit.fixed_peakAuxiliarySpace (inner capacity arms) path

lemma counterScope_resident (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (counterScope capacity arms).Path) :
    (counterScope capacity arms).peakResidentSpace path =
      (Frame.context ctx (controlWidth capacity)).residentSpace := by
  unfold counterScope at path ⊢
  rw [Circuit.peakResidentSpace_workspace, Circuit.peakResidentSpace_workspace,
    Circuit.peakResidentSpace_embed]
  apply SpacePool.ext
  intro axis
  change max ((Frame.tagCtx ctx (controlWidth capacity)).residentSpace axis)
    (max ((Frame.counterCtx ctx (controlWidth capacity)).residentSpace axis)
      ((Frame.context ctx (controlWidth capacity)).residentSpace axis)) = _
  rw [frame_resident]
  change max (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
    ctx.residentSpace axis)
    (max (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis + ctx.residentSpace axis))
      (SpacePool.ofShape .bit axis +
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
          (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.residentSpace axis)))) = SpacePool.ofShape .bit axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis + ctx.residentSpace axis))
  rw [Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]

lemma counterScope_auxiliary (capacity : Nat)
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (counterScope capacity arms).Path) :
    (counterScope capacity arms).peakAuxiliarySpace path =
      (Frame.context ctx (controlWidth capacity)).auxiliarySpace := by
  unfold counterScope at path ⊢
  rw [Circuit.peakAuxiliarySpace_workspace, Circuit.peakAuxiliarySpace_workspace,
    Circuit.peakAuxiliarySpace_embed]
  apply SpacePool.ext
  intro axis
  change max ((Frame.tagCtx ctx (controlWidth capacity)).auxiliarySpace axis)
    (max ((Frame.counterCtx ctx (controlWidth capacity)).auxiliarySpace axis)
      ((Frame.context ctx (controlWidth capacity)).auxiliarySpace axis)) = _
  rw [frame_auxiliary]
  change max (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
    ctx.auxiliarySpace axis)
    (max (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis + ctx.auxiliarySpace axis))
      (SpacePool.ofShape .bit axis +
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
          (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.auxiliarySpace axis)))) = SpacePool.ofShape .bit axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis + ctx.auxiliarySpace axis))
  rw [Nat.max_eq_right (by omega), Nat.max_eq_right (by omega)]

lemma final_resident (capacity : Nat)
    (path : (Native.leaf (model := model) (allowAllocation := true)
      (clearWordOp (tagInTag (ctx := ctx) capacity))).Path) :
    (Native.leaf (model := model) (allowAllocation := true)
      (clearWordOp (tagInTag (ctx := ctx) capacity))).peakResidentSpace path =
        (Frame.tagCtx ctx (controlWidth capacity)).residentSpace :=
  Circuit.peakResidentSpace_classical (BitWord.selectedApplication
    (clearWordOp (tagInTag (ctx := ctx) capacity))) path

lemma final_auxiliary (capacity : Nat)
    (path : (Native.leaf (model := model) (allowAllocation := true)
      (clearWordOp (tagInTag (ctx := ctx) capacity))).Path) :
    (Native.leaf (model := model) (allowAllocation := true)
      (clearWordOp (tagInTag (ctx := ctx) capacity))).peakAuxiliarySpace path =
        (Frame.tagCtx ctx (controlWidth capacity)).auxiliarySpace :=
  Circuit.peakAuxiliarySpace_classical (BitWord.selectedApplication
    (clearWordOp (tagInTag (ctx := ctx) capacity))) path

/-- Exact peak includes the original complete caller and three actual classical controls. -/
lemma code_resident (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (code capacity input arms).Path) :
    (code capacity input arms).peakResidentSpace path =
      (Frame.context ctx (controlWidth capacity)).residentSpace := by
  unfold code at path ⊢
  rw [Circuit.peakResidentSpace_workspace, Circuit.peakResidentSpace_seq,
    Circuit.peakResidentSpace_seq, BitWidth.Size.Scope.code_resident,
    counterScope_resident, final_resident]
  apply SpacePool.ext
  intro axis
  have dominated := bit_space_le_word (kind := model.kind) (controlWidth capacity)
    (controlWidth_positive capacity) axis
  rw [frame_resident]
  change max (ctx.residentSpace axis)
    (max (SpacePool.ofShape .bit axis + (SpacePool.ofShape .bit axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.residentSpace axis)))
      (max (SpacePool.ofShape .bit axis +
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
          (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.residentSpace axis)))
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.residentSpace axis))) =
    SpacePool.ofShape .bit axis + (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis + ctx.residentSpace axis))
  let bit := SpacePool.ofShape .bit axis
  let word := SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis
  let base := ctx.residentSpace axis
  have dominated' : bit ≤ word := dominated
  change max base (max (bit + (bit + (word + base)))
    (max (bit + (word + (word + base))) (word + base))) = bit + (word + (word + base))
  have tagBound : word + base ≤ bit + (word + (word + base)) := by omega
  have sizeBound : bit + (bit + (word + base)) ≤ bit + (word + (word + base)) := by omega
  have oldBound : base ≤ bit + (word + (word + base)) := by omega
  rw [Nat.max_eq_left tagBound, Nat.max_eq_right sizeBound, Nat.max_eq_right oldBound]

lemma code_auxiliary (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (code capacity input arms).Path) :
    (code capacity input arms).peakAuxiliarySpace path =
      (Frame.context ctx (controlWidth capacity)).auxiliarySpace := by
  unfold code at path ⊢
  rw [Circuit.peakAuxiliarySpace_workspace, Circuit.peakAuxiliarySpace_seq,
    Circuit.peakAuxiliarySpace_seq, BitWidth.Size.Scope.code_auxiliary,
    counterScope_auxiliary, final_auxiliary]
  apply SpacePool.ext
  intro axis
  have dominated := bit_space_le_word (kind := model.kind) (controlWidth capacity)
    (controlWidth_positive capacity) axis
  rw [frame_auxiliary]
  change max (ctx.auxiliarySpace axis)
    (max (SpacePool.ofShape .bit axis + (SpacePool.ofShape .bit axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.auxiliarySpace axis)))
      (max (SpacePool.ofShape .bit axis +
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
          (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.auxiliarySpace axis)))
        (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
            ctx.auxiliarySpace axis))) =
    SpacePool.ofShape .bit axis + (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis +
      (SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis + ctx.auxiliarySpace axis))
  let bit := SpacePool.ofShape .bit axis
  let word := SpacePool.ofShape (.unsignedWord (controlWidth capacity)) axis
  let base := ctx.auxiliarySpace axis
  have dominated' : bit ≤ word := dominated
  change max base (max (bit + (bit + (word + base)))
    (max (bit + (word + (word + base))) (word + base))) = bit + (word + (word + base))
  have tagBound : word + base ≤ bit + (word + (word + base)) := by omega
  have sizeBound : bit + (bit + (word + base)) ≤ bit + (word + (word + base)) := by omega
  have oldBound : base ≤ bit + (word + (word + base)) := by omega
  rw [Nat.max_eq_left tagBound, Nat.max_eq_right sizeBound, Nat.max_eq_right oldBound]

lemma code_resident_bits (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (sourceWidth capacity)))
    (arms : Fin (sourceWidth capacity + 1) → Circuit model ctx ctx false)
    (path : (code capacity input arms).Path) :
    SpacePool.count .classicalBits ((code capacity input arms).peakResidentSpace path) =
      SpacePool.count .classicalBits ctx.residentSpace + 2 * controlWidth capacity + 1 := by
  rw [code_resident, frame_resident]
  simp only [SpacePool.count_add, SpacePool.count_classicalBits_ofShape, CShape.bitWidth]
  omega

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Scope
