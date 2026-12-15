/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Nearest.StoredOrder
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Nearest.Shared.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Reused scratch in stored-order recovery and verification against the original points -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest

noncomputable section

open Execution ClassicalRoutines.FiniteCyclicDLP

/-- The exposure, scalar multiplication and comparison do not keep one another's scratch. -/
def storedCheckerSpace (kind : ProblemKind) (width capacity : Nat) : SpacePool kind :=
  let t := capacity + 4
  let recover := ((RawRecovery.Nearest.preparationShapes t).map
    (SpacePool.ofShape (kind := kind))).sum + RawRecovery.Native.singleExposureActiveSpace kind t
  let scalar := ScalarMul.Native.Runtime.Input.scratchSpace kind width
  let compare := ((PointEquality.Native.scratchShapes width).map
    (SpacePool.ofShape (kind := kind))).sum
  SpacePool.max recover (SpacePool.max scalar compare)

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind}

private def checkerFits (code : Circuit model ctx ctx) (scratch : SpacePool model.kind) : Prop :=
  ∀ path, code.peakResidentSpace path ≤ scratch + ctx.residentSpace ∧
    code.peakAuxiliarySpace path ≤ scratch + ctx.auxiliarySpace

private lemma checkerFits.seq {first second : Circuit model ctx ctx}
    {left right : SpacePool model.kind} (start : checkerFits first left)
    (finish : checkerFits second right) :
    checkerFits (first.seq second) (SpacePool.max left right) := by
  intro path
  rw [Circuit.peakResidentSpace_seq, Circuit.peakAuxiliarySpace_seq]
  have before := start path.1
  have after := finish path.2
  exact ⟨SpacePool.max_le (before.1.trans (add_le_add (SpacePool.le_max_left _ _) le_rfl))
      (after.1.trans (add_le_add (SpacePool.le_max_right _ _) le_rfl)),
    SpacePool.max_le (before.2.trans (add_le_add (SpacePool.le_max_left _ _) le_rfl))
      (after.2.trans (add_le_add (SpacePool.le_max_right _ _) le_rfl))⟩

variable [BitWord.Selected model] {width capacity : Nat}

private lemma checkerFits.andFlag (read : CInputRef ctx .bit) (out : CWriteRef ctx .bit) :
    checkerFits (BitWord.instruction (execution := model) (conjunctionOp read out)) 0 := by
  intro path
  unfold BitWord.instruction
  rw [Circuit.peakResidentSpace_classical, Circuit.peakAuxiliarySpace_classical, zero_add, zero_add]
  exact ⟨le_rfl, le_rfl⟩

/-- The two point buffers and the retained scalar are already present in the caller. -/
lemma stored_checker_space_le
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (sample : CInputRef ctx (.fixedVector ((capacity + 4) + (capacity + 4)) (.finite 2)))
    (inverseSuccess : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord (capacity + 4)))
    (reconstruction : CWriteRef ctx .bit)
    (scalarResult : CWriteRef ctx (PointShape width)) (accepted : CWriteRef ctx .bit)
    (path : (recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted).Path) :
    let code := recoverAndVerifyStored (model := model) input sample inverseSuccess candidate
      reconstruction scalarResult accepted
    let scratch := storedCheckerSpace model.kind width capacity
    code.peakResidentSpace path ≤ scratch + ctx.residentSpace ∧
      code.peakAuxiliarySpace path ≤ scratch + ctx.auxiliarySpace := by
  suffices fits : checkerFits (recoverAndVerifyStored (model := model) input sample
      inverseSuccess candidate reconstruction scalarResult accepted)
        (storedCheckerSpace model.kind width capacity) from fits path
  unfold recoverAndVerifyStored verifyStoredInto storedVerificationTail storedCheckerSpace
  refine checkerFits.seq ?_ (checkerFits.seq ?_ ?_)
  · exact fun p => ⟨RawRecovery.Nearest.Shared.singleIntoCells_resident_le
      (model := model) _ _ _ _ _ p, RawRecovery.Nearest.Shared.singleIntoCells_auxiliary_le
      (model := model) _ _ _ _ _ p⟩
  · exact fun p => ⟨ScalarMul.Native.Runtime.Input.into_resident_le (model := model) _ _ _ p,
      ScalarMul.Native.Runtime.Input.into_auxiliary_le (model := model) _ _ _ p⟩
  · have flags := (checkerFits.andFlag (model := model)
      (.storage inverseSuccess.toCStorageRef) accepted).seq
        (checkerFits.andFlag (.storage reconstruction.toCStorageRef) accepted)
    rw [SpacePool.max_zero] at flags
    rw [← SpacePool.max_zero (((PointEquality.Native.scratchShapes width).map
      (SpacePool.ofShape (kind := model.kind))).sum)]
    exact checkerFits.seq (fun p => ⟨PointEquality.Native.compareInto_resident
      (model := model) _ _ _ p, PointEquality.Native.compareInto_auxiliary
      (model := model) _ _ _ p⟩) flags

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.CandidateCheck.Native.Nearest
