/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting.Bounds
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Forward
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SourceWord.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Counts
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Parallel.Arithmetic.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Shift.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Boundary.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Selection.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Predicates.Polynomial

/-! # The four substeps in each controlled cycle and the four outer source words -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel

noncomputable section

def bodyBound (width : Nat) : Nat :=
  2 * (93 * width + 202) + 2 * ControlledParallel.arithmeticBound width +
    (242 * width + 102) + 2 * ControlledPhaseUpdates.phaseBound width

def cycleBound (width : Nat) : Nat := 4 * bodyBound width + ControlledBoundary.boundaryBound width

private lemma body_card (width : Nat) (enough : 2 ≤ width.size) :
    (ControlledParallel.bodyProgram width enough).eventCost.card ≤ bodyBound width := by
  have first := ControlledShiftBlock.actual_shift_card width false
  have second := ControlledParallel.arithmetic_card width
    (NativeMicrostep.positive_of_enough width enough) false
  have third := ControlledSignQuotient.actual_sign_quotient_card width
  have fourth := ControlledParallel.arithmetic_card width
    (NativeMicrostep.positive_of_enough width enough) true
  have fifth := ControlledShiftBlock.actual_shift_card width true
  have sixth := ControlledPhaseUpdates.phase_card width enough false
  have seventh := ControlledPhaseUpdates.phase_card width enough true
  simp only [ControlledParallel.body_nativePool, Multiset.card_add]
  unfold bodyBound
  omega

lemma cycle_card (width : Nat) (enough : 2 ≤ width.size) :
    (ControlledParallel.cycleProgram width enough).eventCost.card ≤ cycleBound width := by
  rw [ControlledParallel.cycleProgram_nativePool, Multiset.card_add, Multiset.card_nsmul]
  exact Nat.add_le_add (Nat.mul_le_mul_left 4 (body_card width enough))
    (ControlledBoundary.actual_boundary_card width enough)

/-- The width of the EEA is the actual modulus length, even for a padded field word.
The source lengths are tallied before adding the physical controls. -/
def eventLimit (p : Nat) : Nat :=
  let w := p.size
  6 * (Work1Constant.gates w (InitialPortProgram.constant p)).length +
    ((6 * (ControlledInitialization.gates p).length + (2 * w - 1) * cycleBound w +
      6 * (ControlledCompletion.gates p).length) + 6 * (OutputPortProgram.gates p).length)

lemma program_card_le (p : Nat) (nontrivial : 1 < p) :
    (program p nontrivial).eventCost.card ≤ eventLimit p := by
  have enough := PredicateLayout.modulus_length_width p nontrivial
  unfold program
  simp only [UnitaryCircuit.seq_eventCost, Multiset.card_add, UnitaryCircuit.iterate_eventCost,
    Multiset.card_nsmul]
  exact Nat.add_le_add (ControlledSourceWord.source_card_bound _ _)
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (ControlledSourceWord.source_card_bound _ _)
          (Nat.mul_le_mul_left _ (cycle_card _ enough)))
        (ControlledSourceWord.source_card_bound _ _))
      (ControlledSourceWord.source_card_bound _ _))

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledParallel
