/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Gates
import all QuantumAlg.Components.Encoded.BitGates.Controlled.Permutation.Parallel.Program

/-!
# Exact matrix transport of every physically placed native instruction

Both programs realize the same action on every encoded input. Completeness
of the target encoding makes this a full matrix equality with exact phases.
-/

namespace QuantumAlg.EncodedBit.FullPlacement

noncomputable section

variable {Source Target : Type} {source : BinaryLabelEncoding Source}
  {target : BinaryLabelEncoding Target}

/-- Native instruction placement and actual circuit placement have the same complete matrix. -/
lemma programList_place_matrix (placement : FullPlacement source target)
    (complete : Function.Surjective target.encode) (oracles : OracleModel)
    (instructions : List (GateSpec source)) (environment : oracles.Interpretation) :
    (GateSpec.programList (QubitLayout.canonical target.width) oracles
      (instructions.map placement.placeGate)).matrix environment =
      (placement.place (GateSpec.programList (QubitLayout.canonical source.width)
        oracles instructions)).matrix environment := by
  have emitted := placement.placeGates_realizes (QubitLayout.canonical target.width)
    oracles (environment := environment) instructions
  have placed := placement.place_realizes
    (GateSpec.realizesList (QubitLayout.canonical source.width) oracles instructions environment)
  exact PermutationParallel.matrix_eq_of_realizes complete (QubitLayout.canonical target.width)
    oracles _ _ (placement.step (GateSpec.stepList instructions)) environment emitted placed

end

end QuantumAlg.EncodedBit.FullPlacement
