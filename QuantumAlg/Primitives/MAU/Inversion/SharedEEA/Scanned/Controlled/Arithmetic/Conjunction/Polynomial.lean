/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Conjunction
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Validity.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Phase.Polynomial

/-! # Complete native resource bounds for the real four-call conjunction -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticConjunction

noncomputable section

def conjunctionBound (width : Nat) : Nat :=
  2 * (2 + 72 * (width + 1)) + 2 * (6 * (30 * width + 246))

lemma conjunction_card (width : Nat) (signed coefficient : Bool) :
    (program width signed coefficient).eventCost.card ≤ conjunctionBound width := by
  have validity := GeometryValidity.full_card width
  have phase := ControlledArithmeticPhase.selected_phase_card width signed coefficient
  simp only [program, UnitaryCircuit.seq_eventCost, ControlledFrame.liftProgram_eventCost,
    Multiset.card_add]
  unfold conjunctionBound
  omega

lemma conjunction_time (width : Nat) (signed coefficient : Bool) :
    (program width signed coefficient).evaluatedEventDepth Resource.Event.quantumDuration ≤
      conjunctionBound width := by
  have validity := GeometryValidity.full_time width
  have phase := ControlledArithmeticPhase.selected_phase_time width signed coefficient
  simp only [program, UnitaryCircuit.evaluatedEventDepth_seq,
    ControlledFrame.liftProgram_quantumTime]
  unfold conjunctionBound
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticConjunction
