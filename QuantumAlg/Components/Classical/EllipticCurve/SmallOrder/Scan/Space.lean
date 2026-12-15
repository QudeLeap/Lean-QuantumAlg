/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources

/-!
# Complete live storage of the bounded point scan

The point, scalar cursor, and match latch remain live throughout the scan.
Infinity initialization, point comparison, and point addition use separate
lexical intervals, so their additional storage takes a maximum. Iteration
reuses these scopes. Both bounds include the caller's entire live context.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace

noncomputable section

/-- The maximum of the three temporary scopes that occur at different times. -/
def activeSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.max (((Add.Native.infinityShapes width).map SpacePool.ofShape).sum)
    (SpacePool.max (((PointEquality.Native.scratchShapes width).map SpacePool.ofShape).sum)
      (Add.Native.Runtime.additionScratchSpace kind width))

/-- The final output word and arithmetic temporaries occupy separate lexical intervals. -/
def bodyActiveSpace (kind : ProblemKind) (width capacity outputWidth : Nat) : SpacePool kind :=
  SpacePool.max (activeSpace kind width) (Finish.additionalSpace kind capacity outputWidth)

/-- All three persistent scan cells coexist with the largest actual temporary scope. -/
def scratchSpace (kind : ProblemKind) (width capacity outputWidth : Nat) : SpacePool kind :=
  ((scratchShapes width capacity).map SpacePool.ofShape).sum +
    bodyActiveSpace kind width capacity outputWidth

/-- The original equal-width instance allocates no finishing word. -/
lemma scratchSpace_same (kind : ProblemKind) (width capacity : Nat) :
    scratchSpace kind width capacity capacity =
      ((scratchShapes width capacity).map SpacePool.ofShape).sum + activeSpace kind width := by
  unfold scratchSpace bodyActiveSpace Finish.additionalSpace
  rw [ite_eq_left rfl, SpacePool.max_zero]

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

private lemma loop_visited (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (loop modulus curveA generator target scratch).Path)
    (visited : RuntimeCtx model.kind)
    (present : visited ∈ (loop modulus curveA generator target scratch).visitedContexts path) :
    visited = ctx ∨ ∃ index : Fin (scanBound capacity),
      visited ∈ (round modulus curveA generator target scratch).visitedContexts (path index) := by
  change visited ∈ ctx :: (List.ofFn (fun index : Fin (scanBound capacity) =>
    (round modulus curveA generator target scratch).visitedContexts
      (path index))).flatten at present
  rcases List.mem_cons.mp present with same | inner
  · exact Or.inl same
  · rcases List.mem_flatten.mp inner with ⟨contexts, listed, member⟩
    rcases List.mem_ofFn.mp listed with ⟨index, rfl⟩
    exact Or.inr ⟨index, member⟩

private lemma initialization_resident_le (scratch : Scratch ctx width capacity)
    (path : (initialization (model := model) scratch).Path) :
    (initialization (model := model) scratch).peakResidentSpace path ≤
      activeSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq (ConstantWord.circuit (model := model) scratch.counter 0)
    (.seq (BitWord.instruction (execution := model) (clearFoundOp scratch))
      (Add.Native.infinityInto (model := model) scratch.current)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (ConstantWord.constantWord_resident_le scratch.counter 0 path.1).trans
      (le_add_of_nonneg_left zero_le)
  · refine (Circuit.peakResidentSpace_seq
      (BitWord.instruction (execution := model) (clearFoundOp scratch))
      (Add.Native.infinityInto (model := model) scratch.current) path.2).le.trans ?_
    apply SpacePool.max_le
    · exact (Circuit.peakResidentSpace_classical _ path.2.1).le.trans
        (le_add_of_nonneg_left zero_le)
    · exact (Add.Native.infinityInto_resident scratch.current path.2.2).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)

private lemma advance_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity)
    (path : (advance modulus curveA generator scratch).Path) :
    (advance modulus curveA generator scratch).peakResidentSpace path ≤
      activeSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq
    (Add.Native.Runtime.addInto modulus curveA (read scratch.current) generator scratch.current)
    (BitWord.instruction (execution := model) (incrementOp scratch)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (Add.Native.Runtime.addInto_resident_le _ _ _ _ _ path.1).trans
      (add_le_add ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
  · exact (Circuit.peakResidentSpace_classical _ path.2).le.trans
      (le_add_of_nonneg_left zero_le)

/-- The selected round uses one temporary scope at a time beside all current resident storage. -/
lemma round_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (round modulus curveA generator target scratch).Path) :
    (round modulus curveA generator target scratch).peakResidentSpace path ≤
      activeSpace model.kind width + ctx.residentSpace := by
  cases path with
  | inl selected =>
      change SpacePool.max ctx.residentSpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact le_add_of_nonneg_left zero_le
  | inr selected =>
      refine (Circuit.peakResidentSpace_seq
        (PointEquality.Native.compareInto (read scratch.current) target scratch.found)
        (.ifBit (read scratch.found) (.id ctx)
          (advance modulus curveA generator scratch)) selected).le.trans ?_
      apply SpacePool.max_le
      · exact (PointEquality.Native.compareInto_resident _ _ _ selected.1).trans
          (add_le_add ((SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
      · cases selected.2 with
        | inl retained =>
            change SpacePool.max ctx.residentSpace 0 ≤ _
            rw [SpacePool.max_zero]
            exact le_add_of_nonneg_left zero_le
        | inr advanced => exact advance_resident_le modulus curveA generator scratch advanced

/-- Repeated rounds reuse their temporary cells without multiplying the resident peak. -/
lemma loop_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (loop modulus curveA generator target scratch).Path) :
    (loop modulus curveA generator target scratch).peakResidentSpace path ≤
      activeSpace model.kind width + ctx.residentSpace := by
  apply Circuit.peakResidentSpace_le_of_visited
  intro visited present
  rcases loop_visited modulus curveA generator target scratch path visited present with
    same | ⟨index, member⟩
  · subst visited
    exact le_add_of_nonneg_left zero_le
  · exact ((round modulus curveA generator target scratch).residentSpace_le_peak_of_visited
      (path index) visited member).trans
        (round_resident_le modulus curveA generator target scratch (path index))

/-- Initialization, all rounds, and final packing preserve the same full resident allowance. -/
lemma body_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (body modulus curveA generator target scratch output).Path) :
    (body modulus curveA generator target scratch output).peakResidentSpace path ≤
      bodyActiveSpace model.kind width capacity outputWidth + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq (initialization (model := model) scratch)
    (.seq (loop modulus curveA generator target scratch)
      (Finish.into (read scratch.found) (read scratch.counter) output)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (initialization_resident_le scratch path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · refine (Circuit.peakResidentSpace_seq (loop modulus curveA generator target scratch)
      (Finish.into (read scratch.found) (read scratch.counter) output) path.2).le.trans ?_
    exact SpacePool.max_le
      ((loop_resident_le modulus curveA generator target scratch path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl))
      ((Finish.into_resident_le _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl))

/-- The complete resident peak includes all three allocated cells and the entire caller context. -/
lemma into_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into capacity modulus curveA generator target output).Path) :
    (into capacity modulus curveA generator target output).peakResidentSpace path ≤
      scratchSpace model.kind width capacity outputWidth + ctx.residentSpace := by
  exact withCellsFrom_resident_le (Transport.id ctx) (scratchShapes width capacity)
    (fun cells _ transport _ => body (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells)
      (transport.liftWrite output)) (bodyActiveSpace model.kind width capacity outputWidth)
    (fun cells _ transport _ selected => body_resident_le _ _ _ _ _ _ selected) path

private lemma initialization_auxiliary_le (scratch : Scratch ctx width capacity)
    (path : (initialization (model := model) scratch).Path) :
    (initialization (model := model) scratch).peakAuxiliarySpace path ≤
      activeSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq (ConstantWord.circuit (model := model) scratch.counter 0)
    (.seq (BitWord.instruction (execution := model) (clearFoundOp scratch))
      (Add.Native.infinityInto (model := model) scratch.current)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (ConstantWord.constantWord_auxiliary_le scratch.counter 0 path.1).trans
      (le_add_of_nonneg_left zero_le)
  · refine (Circuit.peakAuxiliarySpace_seq
      (BitWord.instruction (execution := model) (clearFoundOp scratch))
      (Add.Native.infinityInto (model := model) scratch.current) path.2).le.trans ?_
    apply SpacePool.max_le
    · exact (Circuit.peakAuxiliarySpace_classical _ path.2.1).le.trans
        (le_add_of_nonneg_left zero_le)
    · exact (Add.Native.infinityInto_auxiliary scratch.current path.2.2).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl)

private lemma advance_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity)
    (path : (advance modulus curveA generator scratch).Path) :
    (advance modulus curveA generator scratch).peakAuxiliarySpace path ≤
      activeSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq
    (Add.Native.Runtime.addInto modulus curveA (read scratch.current) generator scratch.current)
    (BitWord.instruction (execution := model) (incrementOp scratch)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (Add.Native.Runtime.addInto_auxiliary_le _ _ _ _ _ path.1).trans
      (add_le_add ((SpacePool.le_max_right _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
  · exact (Circuit.peakAuxiliarySpace_classical _ path.2).le.trans
      (le_add_of_nonneg_left zero_le)

/-- The selected round uses one temporary scope at a time beside all current auxiliary storage. -/
lemma round_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (round modulus curveA generator target scratch).Path) :
    (round modulus curveA generator target scratch).peakAuxiliarySpace path ≤
      activeSpace model.kind width + ctx.auxiliarySpace := by
  cases path with
  | inl selected =>
      change SpacePool.max ctx.auxiliarySpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact le_add_of_nonneg_left zero_le
  | inr selected =>
      refine (Circuit.peakAuxiliarySpace_seq
        (PointEquality.Native.compareInto (read scratch.current) target scratch.found)
        (.ifBit (read scratch.found) (.id ctx)
          (advance modulus curveA generator scratch)) selected).le.trans ?_
      apply SpacePool.max_le
      · exact (PointEquality.Native.compareInto_auxiliary _ _ _ selected.1).trans
          (add_le_add ((SpacePool.le_max_left _ _).trans (SpacePool.le_max_right _ _)) le_rfl)
      · cases selected.2 with
        | inl retained =>
            change SpacePool.max ctx.auxiliarySpace 0 ≤ _
            rw [SpacePool.max_zero]
            exact le_add_of_nonneg_left zero_le
        | inr advanced => exact advance_auxiliary_le modulus curveA generator scratch advanced

/-- Repeated rounds reuse their temporary cells without multiplying the auxiliary peak. -/
lemma loop_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (loop modulus curveA generator target scratch).Path) :
    (loop modulus curveA generator target scratch).peakAuxiliarySpace path ≤
      activeSpace model.kind width + ctx.auxiliarySpace := by
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro visited present
  rcases loop_visited modulus curveA generator target scratch path visited present with
    same | ⟨index, member⟩
  · subst visited
    exact le_add_of_nonneg_left zero_le
  · exact ((round modulus curveA generator target scratch).auxiliarySpace_le_peak_of_visited
      (path index) visited member).trans
        (round_auxiliary_le modulus curveA generator target scratch (path index))

/-- Initialization, all rounds, and final packing preserve the same full auxiliary allowance. -/
lemma body_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (body modulus curveA generator target scratch output).Path) :
    (body modulus curveA generator target scratch output).peakAuxiliarySpace path ≤
      bodyActiveSpace model.kind width capacity outputWidth + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq (initialization (model := model) scratch)
    (.seq (loop modulus curveA generator target scratch)
      (Finish.into (read scratch.found) (read scratch.counter) output)) path).le.trans ?_
  apply SpacePool.max_le
  · exact (initialization_auxiliary_le scratch path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · refine (Circuit.peakAuxiliarySpace_seq (loop modulus curveA generator target scratch)
      (Finish.into (read scratch.found) (read scratch.counter) output) path.2).le.trans ?_
    exact SpacePool.max_le
      ((loop_auxiliary_le modulus curveA generator target scratch path.2.1).trans
        (add_le_add (SpacePool.le_max_left _ _) le_rfl))
      ((Finish.into_auxiliary_le _ _ _ path.2.2).trans
        (add_le_add (SpacePool.le_max_right _ _) le_rfl))

/-- The complete auxiliary peak includes all three allocated cells and the entire caller context. -/
lemma into_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into capacity modulus curveA generator target output).Path) :
    (into capacity modulus curveA generator target output).peakAuxiliarySpace path ≤
      scratchSpace model.kind width capacity outputWidth + ctx.auxiliarySpace := by
  exact withCellsFrom_auxiliary_le (Transport.id ctx) (scratchShapes width capacity)
    (fun cells _ transport _ => body (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells)
      (transport.liftWrite output)) (bodyActiveSpace model.kind width capacity outputWidth)
    (fun cells _ transport _ selected => body_auxiliary_le _ _ _ _ _ _ selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
