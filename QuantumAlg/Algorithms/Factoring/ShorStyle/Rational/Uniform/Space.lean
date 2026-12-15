/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Rational.Even.Space
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Space

/-! # The uniform selected loop retains the original physical space allowance -/

namespace QuantumAlg.Factoring.ShorStyle.Rational

open Canonical Canonical.DeclaredSource.Runtime Execution ClassicalRoutines
open CapacityLoop

noncomputable section

section Loop

variable {ctx : RuntimeCtx .quantum} {width : Nat}
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (refs : CapacityRound.FeedbackRefs ctx width)
    (wires : (CapacityQuery.layout width).wires = ctx.quantumLayout.wires)

private lemma parityAttempt_resident_le (path : (parityAttempt modulus refs wires).Path) :
    (parityAttempt modulus refs wires).peakResidentSpace path ≤
      (next ctx width).residentSpace + CapacityRound.scratchSpace width := by
  cases path with
  | inl choice => exact CapacityLoop.attempt_resident modulus refs wires choice
  | inr choice => exact evenAttempt_resident modulus refs choice

/-- Cumulative retained samples are charged simultaneously with the single active scratch frame. -/
private lemma parityBody_resident_le (count : Nat)
    (path : (parityBody count modulus refs wires).Path) :
    (parityBody count modulus refs wires).peakResidentSpace path ≤
      (context ctx width count).residentSpace + CapacityRound.scratchSpace width := by
  induction count generalizing ctx with
  | zero =>
      exact (Circuit.peakResidentSpace_id (model := CapacityQuery.model width) path).le.trans
        (fun axis => Nat.le_add_right _ _)
  | succ count induction =>
      let first := parityAttempt modulus refs wires
      let remaining := parityBody count (nextInput modulus width) (nextFeedback refs)
        (nextWires wires)
      have firstBound := (parityAttempt_resident_le modulus refs wires path.1).trans
        (add_le_add (context_resident_mono (next ctx width) width count) le_rfl)
      have remainingBound := induction (nextInput modulus width) (nextFeedback refs)
        (nextWires wires) path.2
      exact (Circuit.peakResidentSpace_seq first remaining path).le.trans
        (SpacePool.max_le firstBound remainingBound)

/-- The terminal first-factor pack adds no new live storage. -/
private lemma parityCode_resident_le (count : Nat)
    (path : (parityCode modulus refs wires count).Path) :
    (parityCode modulus refs wires count).peakResidentSpace path ≤
      (context ctx width count).residentSpace + CapacityRound.scratchSpace width := by
  let retained := finalFeedback count refs
  let output := ClassicalOp.packOption (context ctx width count)
    (.product (.storage retained.selector.selection.accepted.toCStorageRef)
      (.storage retained.selector.selection.selected.toCStorageRef)) retained.result
  let tail := BitWord.instruction (execution := CapacityQuery.model width) output
  have packed := Circuit.peakResidentSpace_classical
    (BitWord.selectedApplication (execution := CapacityQuery.model width) output) path.2
  exact (Circuit.peakResidentSpace_seq (parityBody count modulus refs wires) tail path).le.trans
    (SpacePool.max_le (parityBody_resident_le modulus refs wires count path.1)
      (packed.le.trans (fun axis => Nat.le_add_right _ _)))


private lemma parityAttempt_auxiliary_le (path : (parityAttempt modulus refs wires).Path) :
    (parityAttempt modulus refs wires).peakAuxiliarySpace path ≤
      (next ctx width).auxiliarySpace + CapacityRound.scratchSpace width := by
  cases path with
  | inl choice => exact CapacityLoop.attempt_auxiliary modulus refs wires choice
  | inr choice => exact evenAttempt_auxiliary modulus refs choice

/-- Cumulative retained samples are charged simultaneously with the single active scratch frame. -/
private lemma parityBody_auxiliary_le (count : Nat)
    (path : (parityBody count modulus refs wires).Path) :
    (parityBody count modulus refs wires).peakAuxiliarySpace path ≤
      (context ctx width count).auxiliarySpace + CapacityRound.scratchSpace width := by
  induction count generalizing ctx with
  | zero =>
      exact (Circuit.peakAuxiliarySpace_id (model := CapacityQuery.model width) path).le.trans
        (fun axis => Nat.le_add_right _ _)
  | succ count induction =>
      let first := parityAttempt modulus refs wires
      let remaining := parityBody count (nextInput modulus width) (nextFeedback refs)
        (nextWires wires)
      have firstBound := (parityAttempt_auxiliary_le modulus refs wires path.1).trans
        (add_le_add (context_auxiliary_mono (next ctx width) width count) le_rfl)
      have remainingBound := induction (nextInput modulus width) (nextFeedback refs)
        (nextWires wires) path.2
      exact (Circuit.peakAuxiliarySpace_seq first remaining path).le.trans
        (SpacePool.max_le firstBound remainingBound)

/-- The terminal first-factor pack adds no new live storage. -/
private lemma parityCode_auxiliary_le (count : Nat)
    (path : (parityCode modulus refs wires count).Path) :
    (parityCode modulus refs wires count).peakAuxiliarySpace path ≤
      (context ctx width count).auxiliarySpace + CapacityRound.scratchSpace width := by
  let retained := finalFeedback count refs
  let output := ClassicalOp.packOption (context ctx width count)
    (.product (.storage retained.selector.selection.accepted.toCStorageRef)
      (.storage retained.selector.selection.selected.toCStorageRef)) retained.result
  let tail := BitWord.instruction (execution := CapacityQuery.model width) output
  have packed := Circuit.peakAuxiliarySpace_classical
    (BitWord.selectedApplication (execution := CapacityQuery.model width) output) path.2
  exact (Circuit.peakAuxiliarySpace_seq (parityBody count modulus refs wires) tail path).le.trans
    (SpacePool.max_le (parityBody_auxiliary_le modulus refs wires count path.1)
      (packed.le.trans (fun axis => Nat.le_add_right _ _)))

end Loop

open CapacityMachine

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (width : Nat)

/-- The actual uniform run obeys the same live final frame and one scratch allowance. -/
lemma runAtCount_resident_le (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.peakResidentSpace path ≤
      (post base noQuantum width count).residentSpace + CapacityRound.scratchSpace width := by
  cases count with
  | zero =>
      exact (zero_resident base noQuantum width positive path).trans
        (fun axis => Nat.le_add_right _ _)
  | succ count =>
      let initial := ready base noQuantum width
      let round := parityCode (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1)
      have rootBound : initial.peakResidentSpace path.1 ≤
          (post base noQuantum width (count + 1)).residentSpace +
            CapacityRound.scratchSpace width :=
        (ready_resident base noQuantum width path.1).trans
          ((CapacityLoop.context_resident_mono (bank base noQuantum width) width (count + 1)).trans
            (fun axis => Nat.le_add_right _ _))
      have laterBound := parityCode_resident_le (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1) path.2
      exact (Circuit.peakResidentSpace_seq initial round path).le.trans
        (SpacePool.max_le rootBound laterBound)

/-- The actual uniform run obeys the same live final frame and one scratch allowance. -/
lemma runAtCount_auxiliary_le (positive : 0 < width)
    (modulus : CInputRef base (.unsignedWord (width + 1))) (count : Nat)
    (path : (runAtCount base noQuantum width positive modulus count).code.Path) :
    (runAtCount base noQuantum width positive modulus count).code.peakAuxiliarySpace path ≤
      (post base noQuantum width count).auxiliarySpace + CapacityRound.scratchSpace width := by
  cases count with
  | zero =>
      exact (zero_auxiliary base noQuantum width positive path).trans
        (fun axis => Nat.le_add_right _ _)
  | succ count =>
      let initial := ready base noQuantum width
      let round := parityCode (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1)
      have rootBound : initial.peakAuxiliarySpace path.1 ≤
          (post base noQuantum width (count + 1)).auxiliarySpace +
            CapacityRound.scratchSpace width :=
        (ready_auxiliary base noQuantum width path.1).trans
          ((CapacityLoop.context_auxiliary_mono (bank base noQuantum width) width (count + 1)).trans
            (fun axis => Nat.le_add_right _ _))
      have laterBound := parityCode_auxiliary_le (liftInput base noQuantum width modulus)
        (refs base noQuantum width) (bankWires base noQuantum width) (count + 1) path.2
      exact (Circuit.peakAuxiliarySpace_seq initial round path).le.trans
        (SpacePool.max_le rootBound laterBound)

end

end QuantumAlg.Factoring.ShorStyle.Rational
