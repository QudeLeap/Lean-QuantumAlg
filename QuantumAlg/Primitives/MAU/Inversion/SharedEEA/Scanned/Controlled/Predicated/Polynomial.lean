/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.SourceWord.Polynomial
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Source.Control
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Template.Resources.Polynomial
import all QuantumAlg.Components.GateModel.Algorithm.Resources

/-! # Polynomial bounds for actual predicate compute, selected payload and reverse -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledPredicated

noncomputable section
open EncodedBit

private lemma source_sum_le {Data : Type} {encoding : BinaryLabelEncoding Data}
    (body : List (GateSpec encoding)) :
    (body.map GateSpec.toffoliMultiplicity).sum + (body.map GateSpec.cnotMultiplicity).sum +
      (body.map GateSpec.xMultiplicity).sum ≤ 3 * body.length := by
  have first := ArithmeticTemplate.sum_weight GateSpec.xMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.xMultiplicity]) body
  have second := ArithmeticTemplate.sum_weight GateSpec.cnotMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.cnotMultiplicity]) body
  have third := ArithmeticTemplate.sum_weight GateSpec.toffoliMultiplicity 1
    (fun gate => by cases gate <;> simp [GateSpec.toffoliMultiplicity]) body
  omega

lemma predicated_card (width : Nat)
    (prepare middle : List (GateSpec (SharedEEA.encoding width))) :
    (program width prepare middle).eventCost.card ≤ 6 * prepare.length + 6 * middle.length := by
  rw [AlgorithmGate.algorithmGate_unitaryEventCost_card, program_toffoli_count,
    program_cnot_count, program_singleQubit_count]
  have preparation := source_sum_le prepare
  have payload := ControlledSourceWord.source_cost_le middle
  omega

lemma predicated_time (width : Nat)
    (prepare middle : List (GateSpec (SharedEEA.encoding width))) :
    (program width prepare middle).evaluatedEventDepth Resource.Event.quantumDuration ≤
      6 * prepare.length + 6 * middle.length := by
  rw [program_quantumTime]
  have preparation := source_sum_le prepare
  have payload := ControlledSourceWord.source_cost_le middle
  omega

end
end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledPredicated
