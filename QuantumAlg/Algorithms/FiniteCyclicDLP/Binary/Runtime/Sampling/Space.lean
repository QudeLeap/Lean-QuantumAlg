/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-! # Actual comparisons reuse the same storage in every paid slot -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
    {countWidth : Nat}

private lemma selectSlot_resident_le (reads : RetryReads ctx countWidth) (slot : Nat)
    (path : (selectSlot (model := model) reads slot).Path) :
    (selectSlot (model := model) reads slot).peakResidentSpace path ≤ ctx.residentSpace := by
  let load := ConstantWord.circuit (model := model) reads.slot slot
  let compare := BitWord.instruction (execution := model) (compareOp reads)
  refine (Circuit.peakResidentSpace_seq load compare path).le.trans (SpacePool.max_le ?_ ?_)
  · apply Circuit.peakResidentSpace_le_of_visited
    intro visit present
    exact (ConstantWord.constantWord_fold_visited reads.slot _ path.1 visit present) ▸ le_rfl
  · exact (Circuit.peakResidentSpace_classical _ path.2).le

private lemma selectedSlot_resident_le (reads : RetryReads ctx countWidth) (slot : Nat)
    (round : Circuit model ctx ctx) (budget : SpacePool model.kind)
    (entry : ctx.residentSpace ≤ budget)
    (bounded : ∀ p : round.Path, round.peakResidentSpace p ≤ budget)
    (path : (selectedSlot reads slot round).Path) :
    (selectedSlot reads slot round).peakResidentSpace path ≤ budget := by
  let choose := Circuit.ifBit (activeInput reads) round (.id ctx)
  refine (Circuit.peakResidentSpace_seq (selectSlot reads slot) choose path).le.trans ?_
  apply SpacePool.max_le ((selectSlot_resident_le reads slot path.1).trans entry)
  cases path.2 with
  | inl taken => exact bounded taken
  | inr skipped => exact (SpacePool.max_zero _).le.trans entry

/-- Every slot chronologically reuses the same peak envelope of its active body. -/
lemma selectedSampling_resident_le (reads : RetryReads ctx countWidth) (capacity : Nat)
    (labels : Fin capacity → Nat) (round : Fin capacity → Circuit model ctx ctx)
    (budget : SpacePool model.kind) (entry : ctx.residentSpace ≤ budget)
    (bounded : ∀ index path, (round index).peakResidentSpace path ≤ budget)
    (path : (selectedSampling reads capacity labels round).Path) :
    (selectedSampling reads capacity labels round).peakResidentSpace path ≤ budget :=
  Circuit.forRange_resident_le capacity (fun index => selectedSlot reads (labels index) (round
    index)) budget entry
    (fun index => selectedSlot_resident_le reads (labels index) (round index) budget entry
      (bounded index)) path

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
