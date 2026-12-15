/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Resources
import all QuantumAlg.Core.Execution.Trace.Composition

/-!
# Exact resources of actual shared-modulus multiplication

The two real workspaces hold the full product and quotient/remainder pair.
All three native instructions execute while both are live; their actual
serial duration and both space projections are preserved exactly.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Allocation leaves the literal three-operation native trace unchanged. -/
lemma nativePower_scopedMultiply_eventTrace
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (scopedMultiply (model := model) left right modulus output).Path) :
    (scopedMultiply (model := model) left right modulus output).eventTrace path =
      multiplyEvents model width :=
  nativePowerMultiply_eventTrace (underMultiply left width) (underMultiply right width)
    (underMultiply modulus width) (productCell ctx width) (divisionCell ctx width)
    (writeUnderMultiply output width) path

/-- Each actual native operation retains its serial duration in the lexical program. -/
lemma nativePower_scopedMultiply_durationDepth
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (scopedMultiply (model := model) left right modulus output).Path) :
    (scopedMultiply (model := model) left right modulus output).depth duration path =
      ((multiplyEvents model width).map duration).sum := by
  change (multiplyBody (model := model) (underMultiply left width) (underMultiply right width)
    (underMultiply modulus width) (productCell ctx width) (divisionCell ctx width)
    (writeUnderMultiply output width)).Path at path
  change (BitWord.instruction (execution := model)
      (productOp (underMultiply left width) (underMultiply right width)
        (productCell ctx width))).depth duration path.1 +
    ((BitWord.instruction (execution := model)
      (divisionOp (productCell ctx width) (underMultiply modulus width)
        (divisionCell ctx width))).depth duration path.2.1 +
      (BitWord.instruction (execution := model)
        (remainderOp (divisionCell ctx width) (writeUnderMultiply output width))).depth
          duration path.2.2) = _
  rw [BitWord.bitWord_instruction_depth, BitWord.bitWord_instruction_depth,
    BitWord.bitWord_instruction_depth]
  rfl

private lemma multiplyScratchSpace_eq (kind : ProblemKind) (width : Nat) :
    SpacePool.ofShape (divisionShape width) +
      SpacePool.ofShape (.unsignedWord (width + width)) = additionalSpace kind width := by
  cases kind <;> ext axis
  all_goals cases axis <;> simp [additionalSpace, divisionShape,
    SpacePool.ofShape, CShape.bitWidth]; omega

/-- Both real scratch cells coexist, and no other context is visited. -/
lemma nativePower_scopedMultiply_resident
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (scopedMultiply (model := model) left right modulus output).Path) :
    (scopedMultiply (model := model) left right modulus output).peakResidentSpace path =
      additionalSpace model.kind width + ctx.residentSpace := by
  apply le_antisymm
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visited present
    simpa only [add_comm] using resident_of_multiply_context ctx width visited
      (nativePower_scopedMultiply_visited left right modulus output path visited present)
  · have inner : (divisionCtx ctx width).residentSpace =
        additionalSpace model.kind width + ctx.residentSpace := by
      change SpacePool.ofShape (divisionShape width) +
        (SpacePool.ofShape (.unsignedWord (width + width)) + ctx.residentSpace) = _
      rw [← add_assoc, multiplyScratchSpace_eq model.kind width]
    rw [← inner]
    apply Circuit.residentSpace_le_peak_of_visited _ path (divisionCtx ctx width)
    change divisionCtx ctx width ∈ [ctx, productCtx ctx width, divisionCtx ctx width,
      divisionCtx ctx width, divisionCtx ctx width, productCtx ctx width, ctx]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- Both real scratch cells coexist, and no other context is visited. -/
lemma nativePower_scopedMultiply_auxiliary
    (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (scopedMultiply (model := model) left right modulus output).Path) :
    (scopedMultiply (model := model) left right modulus output).peakAuxiliarySpace path =
      additionalSpace model.kind width + ctx.auxiliarySpace := by
  apply le_antisymm
  · apply Circuit.peakAuxiliarySpace_le_of_visited
    intro visited present
    simpa only [add_comm] using auxiliary_of_multiply_context ctx width visited
      (nativePower_scopedMultiply_visited left right modulus output path visited present)
  · have inner : (divisionCtx ctx width).auxiliarySpace =
        additionalSpace model.kind width + ctx.auxiliarySpace := by
      change SpacePool.ofShape (divisionShape width) +
        (SpacePool.ofShape (.unsignedWord (width + width)) + ctx.auxiliarySpace) = _
      rw [← add_assoc, multiplyScratchSpace_eq model.kind width]
    rw [← inner]
    apply Circuit.auxiliarySpace_le_peak_of_visited _ path (divisionCtx ctx width)
    change divisionCtx ctx width ∈ [ctx, productCtx ctx width, divisionCtx ctx width,
      divisionCtx ctx width, divisionCtx ctx width, productCtx ctx width, ctx]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower
