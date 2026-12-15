/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Source.Control
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Polynomial native bounds for the actual complete selected source word -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSourceWord

noncomputable section
open EncodedBit

lemma source_cost_le {Data : Type} {encoding : BinaryLabelEncoding Data}
    (body : List (GateSpec encoding)) :
    (body.map GateSpec.xMultiplicity).sum + (body.map GateSpec.cnotMultiplicity).sum +
      4 * (body.map GateSpec.toffoliMultiplicity).sum ≤ 6 * body.length := by
  have first := ArithmeticTemplate.sum_weight GateSpec.xMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.xMultiplicity]) body
  have second := ArithmeticTemplate.sum_weight GateSpec.cnotMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.cnotMultiplicity]) body
  have third := ArithmeticTemplate.sum_weight GateSpec.toffoliMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.toffoliMultiplicity]) body
  omega

lemma source_card_bound (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    (program width body).eventCost.card ≤ 6 * body.length := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, program_toffoli_count,
    program_cnot_count, program_singleQubit_count, Nat.zero_add]
  simpa only [Nat.add_assoc] using source_cost_le body

lemma source_time_bound (width : Nat) (body : List (GateSpec (SharedEEA.encoding width))) :
    (program width body).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * body.length := by
  rw [program_quantumTime]
  exact source_cost_le body

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledSourceWord
