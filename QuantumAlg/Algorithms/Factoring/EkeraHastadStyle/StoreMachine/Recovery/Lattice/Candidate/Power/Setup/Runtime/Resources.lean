/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Setup.Runtime
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Accounting
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Resources
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Actual native resources of the borrowed-modulus shared recovery setup -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateModularSetup

open Execution
open ClassicalRoutines.Modular.NativePower

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth : Nat}

/-- These are the five actual preparation events at their original word widths. -/
def runtimePrepareTrace (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : List (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.residueEncoding .pack width)),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize sourceWidth (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize (width + 1) width)),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .decrement width)),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .shiftRight width))]

lemma runtimePrepare_eventTrace (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimePrepareInto (model := model) modulus refs).Path) :
    (runtimePrepareInto (model := model) modulus refs).eventTrace path =
      runtimePrepareTrace model sourceWidth (modulusBits N) := by
  simp only [runtimePrepareInto, Circuit.eventTrace, BitWord.bitWord_instruction_eventTrace,
    runtimePrepareTrace, packOp, copyModulus, resizeExponent, decrementExponent, halveExponent]
  rfl

/-- The independent allowance combines exact preparation with the original exponent loop bound. -/
def runtimeSetupEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (sourceWidth width : Nat) : ResourcePool model :=
  ResourcePool.ofList (runtimePrepareTrace model sourceWidth width) +
    Runtime.eventEnvelope model width width

lemma runtimeSetup_pool_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimeSetupInto (model := model) modulus refs).Path) :
    (runtimeSetupInto (model := model) modulus refs).resourcePool path ≤
      runtimeSetupEnvelope model sourceWidth (modulusBits N) := by
  change ResourcePool.ofList ((runtimePrepareInto (model := model) modulus refs).eventTrace
    path.1 ++ (Runtime.Borrowed.into (model := model) (writeInput refs.modulus)
      (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower).eventTrace
        path.2) ≤ _
  rw [ResourcePool.ofList_append, runtimePrepare_eventTrace]
  exact add_le_add le_rfl (Runtime.Borrowed.into_pool_le (writeInput refs.modulus)
    (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower path.2)

/-- Packing and the four actual word updates take exactly five serial unit steps. -/
lemma runtimePrepare_unitDepth (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimePrepareInto (model := model) modulus refs).Path) :
    (runtimePrepareInto (model := model) modulus refs).depth (fun _ => 1) path = 5 := by
  simp only [runtimePrepareInto]
  rfl

/-- Shared setup charges five operand steps and an actual width-many target-power operation. -/
lemma runtimeSetup_unitDepth_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimeSetupInto (model := model) modulus refs).Path) :
    (runtimeSetupInto (model := model) modulus refs).depth (fun _ => 1) path ≤
      9 + 6 * modulusBits N := by
  let prepare := runtimePrepareInto (model := model) modulus refs
  let powerCode := Runtime.Borrowed.into (model := model) (writeInput refs.modulus)
    (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower
  change prepare.depth (fun _ => 1) path.1 + powerCode.depth (fun _ => 1) path.2 ≤ _
  rw [runtimePrepare_unitDepth modulus refs path.1]
  have power : powerCode.depth (fun _ => 1) path.2 ≤ 4 + 6 * modulusBits N :=
    Runtime.Borrowed.into_unitDepth_le (writeInput refs.modulus) (writeInput refs.generator)
      (writeInput refs.targetExponent) refs.targetPower path.2
  omega

private lemma runtimePrepare_resident (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimePrepareInto (model := model) modulus refs).Path) :
    (runtimePrepareInto (model := model) modulus refs).peakResidentSpace path =
      ctx.residentSpace := by
  change Circuit.peak RuntimeCtx.residentSpace [ctx, ctx, ctx, ctx, ctx] = _
  simp only [Circuit.peak, List.foldr_cons, List.foldr_nil, SpacePool.max_zero, SpacePool.max_self]

private lemma runtimePrepare_auxiliary (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimePrepareInto (model := model) modulus refs).Path) :
    (runtimePrepareInto (model := model) modulus refs).peakAuxiliarySpace path =
      ctx.auxiliarySpace := by
  change Circuit.peak RuntimeCtx.auxiliarySpace [ctx, ctx, ctx, ctx, ctx] = _
  simp only [Circuit.peak, List.foldr_cons, List.foldr_nil, SpacePool.max_zero, SpacePool.max_self]

lemma runtimeSetup_space_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (path : (runtimeSetupInto (model := model) modulus refs).Path) :
    (runtimeSetupInto (model := model) modulus refs).peakResidentSpace path ≤
        ctx.residentSpace + Runtime.Borrowed.scratch model.kind (modulusBits N) ∧
      (runtimeSetupInto (model := model) modulus refs).peakAuxiliarySpace path ≤
        ctx.auxiliarySpace + Runtime.Borrowed.scratch model.kind (modulusBits N) := by
  let prepare := runtimePrepareInto (model := model) modulus refs
  let powerCode := Runtime.Borrowed.into (model := model) (writeInput refs.modulus)
    (writeInput refs.generator) (writeInput refs.targetExponent) refs.targetPower
  have power := Runtime.Borrowed.into_space_le (model := model)
    (writeInput refs.modulus) (writeInput refs.generator)
    (writeInput refs.targetExponent) refs.targetPower path.2
  unfold runtimeSetupInto
  rw [Circuit.peakResidentSpace_seq prepare powerCode path,
    Circuit.peakAuxiliarySpace_seq prepare powerCode path,
    runtimePrepare_resident modulus refs path.1, runtimePrepare_auxiliary modulus refs path.1]
  exact ⟨SpacePool.max_le (le_add_of_nonneg_right zero_le) power.1,
    SpacePool.max_le (le_add_of_nonneg_right zero_le) power.2⟩

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidateModularSetup
