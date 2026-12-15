/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Reverse.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Window.Body

/-! # Independent linear bounds of the actual complete six-traversal arithmetic window -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticWindow

noncomputable section
open ArithmeticTemplate

private lemma window_stage_card (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (ArithmeticWindow.stageProgram width stage).eventCost.card ≤ 1 + 72 * (width + 1) := by
  have forward (selected : ArithmeticTemplate.Stage) :
      (ArithmeticTemplate.forwardProgram width selected).eventCost.card ≤
        1 + 72 * (width + 1) := by
    rw [ArithmeticTemplate.forwardProgram_eventCost]
    simp only [Multiset.card_add, ResourcePool.singleton, Multiset.card_replicate]
    exact Nat.add_le_add_left (template_card_polynomial width selected) 1
  cases stage with
  | preXor => exact forward .preXor
  | descendingXor =>
      exact (congrArg Multiset.card
        (ArithmeticTemplate.reverseProgram_eventCost width .descendingXor)).trans_le
          (forward .descendingXor)
  | carry => exact forward .carry
  | descendingUncompute =>
      exact (congrArg Multiset.card
        (ArithmeticTemplate.reverseProgram_eventCost width .descendingUncompute)).trans_le
          (forward .descendingUncompute)
  | ascendingXor => exact forward .ascendingXor
  | finalXor => exact forward .finalXor

private lemma window_stage_time (width : Nat) (stage : ArithmeticTemplate.Stage) :
    (ArithmeticWindow.stageProgram width stage).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ 1 + 56 * (width + 1) := by
  have forward (selected : ArithmeticTemplate.Stage) :
      (ArithmeticTemplate.forwardProgram width selected).evaluatedEventDepth
        Resource.Event.quantumDuration ≤ 1 + 56 * (width + 1) := by
    rw [ArithmeticTemplate.forwardProgram_quantumTime]
    exact Nat.add_le_add_left (template_time_polynomial width selected) 1
  cases stage with
  | preXor => exact forward .preXor
  | descendingXor =>
      exact (ArithmeticTemplate.reverseProgram_quantumTime width .descendingXor).trans_le
        (forward .descendingXor)
  | carry => exact forward .carry
  | descendingUncompute =>
      exact (ArithmeticTemplate.reverseProgram_quantumTime width .descendingUncompute).trans_le
        (forward .descendingUncompute)
  | ascendingXor => exact forward .ascendingXor
  | finalXor => exact forward .finalXor

private lemma stages_card (width : Nat) (stages : List ArithmeticTemplate.Stage) :
    (ArithmeticWindow.stagesProgram width stages).eventCost.card ≤
      stages.length * (1 + 72 * (width + 1)) := by
  induction stages with
  | nil => exact Nat.zero_le _
  | cons stage rest ih =>
      rw [ArithmeticWindow.stagesProgram, UnitaryCircuit.seq_eventCost, Multiset.card_add]
      exact (Nat.add_le_add (window_stage_card width stage) ih).trans_eq (by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm])

private lemma stages_time (width : Nat) (stages : List ArithmeticTemplate.Stage) :
    (ArithmeticWindow.stagesProgram width stages).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ stages.length * (1 + 56 * (width + 1)) := by
  induction stages with
  | nil => exact Nat.zero_le _
  | cons stage rest ih =>
      rw [ArithmeticWindow.stagesProgram, UnitaryCircuit.evaluatedEventDepth_seq]
      exact (Nat.add_le_add (window_stage_time width stage) ih).trans_eq (by
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm])

/-- All six actual native traversals, including both adjoints, are charged. -/
lemma actual_window_card (width : Nat) :
    (ArithmeticWindow.program width).eventCost.card ≤ 6 * (1 + 72 * (width + 1)) := by
  simpa only [ArithmeticWindow.program, ArithmeticWindow.stages, List.length_cons,
    List.length_nil, Nat.reduceAdd] using stages_card width ArithmeticWindow.stages

/-- The same six actual traversals supply this complete quantum-duration bound. -/
lemma actual_window_time (width : Nat) :
    (ArithmeticWindow.program width).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * (1 + 56 * (width + 1)) := by
  simpa only [ArithmeticWindow.program, ArithmeticWindow.stages, List.length_cons,
    List.length_nil, Nat.reduceAdd] using stages_time width ArithmeticWindow.stages

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticWindow
