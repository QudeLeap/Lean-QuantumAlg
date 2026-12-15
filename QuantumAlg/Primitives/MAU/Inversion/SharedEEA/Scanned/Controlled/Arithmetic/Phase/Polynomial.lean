/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Phase
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial

/-! # Independent bounds for actual externally controlled source-phase guards -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticPhase

noncomputable section
open EncodedBit

private lemma guard_length (width : Nat) (signed coefficient : Bool) :
    (ArithmeticGuard.gates width signed coefficient).length ≤ 30 * width + 246 := by
  have first := ArithmeticGuard.signedGates_length_le width coefficient
  have second := ArithmeticGuard.lowGates_length_le width coefficient
  have size : width.size ≤ width := Nat.size_le.mpr Nat.lt_two_pow_self
  cases signed <;> cases coefficient <;>
    simp only [ArithmeticGuard.gates, Bool.false_eq_true, ite_false, ite_true] at * <;> omega

private lemma guard_counts (width : Nat) (signed coefficient : Bool) :
    ((ArithmeticGuard.gates width signed coefficient).map GateSpec.xMultiplicity).sum +
      (((ArithmeticGuard.gates width signed coefficient).map GateSpec.cnotMultiplicity).sum +
        4 * ((ArithmeticGuard.gates width signed coefficient).map
          GateSpec.toffoliMultiplicity).sum) ≤
      6 * (30 * width + 246) := by
  have first := ArithmeticTemplate.sum_weight GateSpec.xMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.xMultiplicity])
    (ArithmeticGuard.gates width signed coefficient)
  have second := ArithmeticTemplate.sum_weight GateSpec.cnotMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.cnotMultiplicity])
    (ArithmeticGuard.gates width signed coefficient)
  have third := ArithmeticTemplate.sum_weight GateSpec.toffoliMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.toffoliMultiplicity])
    (ArithmeticGuard.gates width signed coefficient)
  have length := guard_length width signed coefficient
  omega

lemma selected_phase_card (width : Nat) (signed coefficient : Bool) :
    (program width signed coefficient).eventCost.card ≤ 6 * (30 * width + 246) := by
  change (ExternalWord.program (Scanned.encoding width)
    (ArithmeticGuard.gates width signed coefficient)).eventCost.card ≤ _
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, ExternalWord.program_toffoli_count,
    ExternalWord.program_cnot_count, ExternalWord.program_singleQubit_count, Nat.zero_add]
  exact guard_counts width signed coefficient

lemma selected_phase_time (width : Nat) (signed coefficient : Bool) :
    (program width signed coefficient).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * (30 * width + 246) := by
  change (ExternalWord.program (Scanned.encoding width)
    (ArithmeticGuard.gates width signed coefficient)).evaluatedEventDepth _ ≤ _
  rw [ExternalWord.program_quantumTime]
  simpa only [Nat.add_assoc] using guard_counts width signed coefficient

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticPhase
