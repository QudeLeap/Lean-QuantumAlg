/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Resources.Polynomial
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Window.Body.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Reverse.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Signed.Window.Body

/-! # Independent bounds for all six actual signed arithmetic traversals -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticSignedWindow

noncomputable section
open ArithmeticTemplate

private lemma signed_stage_card (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (stageProgram width stage).eventCost.card ≤ 1 + 96 * (width + 1) := by
  have forward (kind : ArithmeticTop.Kind) :
      (ArithmeticSigned.forwardProgram width kind).eventCost.card ≤
        1 + 96 * (width + 1) := by
    rw [ArithmeticSigned.forwardProgram_eventCost]
    simp only [Multiset.card_add, ResourcePool.singleton, Multiset.card_replicate]
    exact Nat.add_le_add_left (ArithmeticSigned.signed_card width kind) 1
  have ordinary (selected : ArithmeticTemplate.Stage) :=
    (ArithmeticWindow.window_stage_card width selected).trans
      (show 1 + 72 * (width + 1) ≤ 1 + 96 * (width + 1) by omega)
  cases stage with
  | preXor => exact ordinary .preXor
  | descendingXor =>
      exact (congrArg Multiset.card
        (ArithmeticSigned.reverseProgram_eventCost width .pre)).trans_le (forward .pre)
  | carry => exact forward .carry
  | descendingUncompute => exact ordinary .descendingUncompute
  | ascendingXor => exact ordinary .ascendingXor
  | finalXor => exact ordinary .finalXor

private lemma signed_stage_time (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (stageProgram width stage).evaluatedEventDepth Resource.Event.quantumDuration ≤
      1 + 72 * (width + 1) := by
  have forward (kind : ArithmeticTop.Kind) :
      (ArithmeticSigned.forwardProgram width kind).evaluatedEventDepth
          Resource.Event.quantumDuration ≤ 1 + 72 * (width + 1) := by
    rw [ArithmeticSigned.forwardProgram_quantumTime]
    exact Nat.add_le_add_left (ArithmeticSigned.signed_time width kind) 1
  have ordinary (selected : ArithmeticTemplate.Stage) :=
    (ArithmeticWindow.window_stage_time width selected).trans
      (show 1 + 56 * (width + 1) ≤ 1 + 72 * (width + 1) by omega)
  cases stage with
  | preXor => exact ordinary .preXor
  | descendingXor =>
      exact (ArithmeticSigned.reverseProgram_quantumTime width .pre).trans_le (forward .pre)
  | carry => exact forward .carry
  | descendingUncompute => exact ordinary .descendingUncompute
  | ascendingXor => exact ordinary .ascendingXor
  | finalXor => exact ordinary .finalXor

private lemma stages_card (width : Nat) (stages : List ArithmeticTemplate.Stage) :
    (stagesProgram width stages).eventCost.card ≤
      stages.length * (1 + 96 * (width + 1)) := by
  induction stages with
  | nil => exact Nat.zero_le _
  | cons stage rest ih =>
      rw [stagesProgram, UnitaryCircuit.seq_eventCost, Multiset.card_add]
      exact (Nat.add_le_add (signed_stage_card width stage) ih).trans_eq (by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm])

private lemma stages_time (width : Nat) (stages : List ArithmeticTemplate.Stage) :
    (stagesProgram width stages).evaluatedEventDepth Resource.Event.quantumDuration ≤
      stages.length * (1 + 72 * (width + 1)) := by
  induction stages with
  | nil => exact Nat.zero_le _
  | cons stage rest ih =>
      rw [stagesProgram, UnitaryCircuit.evaluatedEventDepth_seq]
      exact (Nat.add_le_add (signed_stage_time width stage) ih).trans_eq (by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm])

lemma signed_window_card (width : Nat) :
    (program width).eventCost.card ≤ 6 * (1 + 96 * (width + 1)) := by
  simpa only [program, ArithmeticWindow.stages, List.length_cons, List.length_nil,
    Nat.reduceAdd] using stages_card width ArithmeticWindow.stages

lemma signed_window_time (width : Nat) :
    (program width).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * (1 + 72 * (width + 1)) := by
  simpa only [program, ArithmeticWindow.stages, List.length_cons, List.length_nil,
    Nat.reduceAdd] using stages_time width ArithmeticWindow.stages

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticSignedWindow
