/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement
import all QuantumAlg.Components.Encoded.BitGates.FullPlacement.Gates
import all QuantumAlg.Components.Gates.SingleQubit.Product

/-! # Full matrix products through the actual completed subsystem placement -/

namespace QuantumAlg.EncodedBit.WireSubsystem

noncomputable section

variable {Source Target : Type} {source : BinaryLabelEncoding Source}
    {target : BinaryLabelEncoding Target}

/-- The completed placement extends the original matrix product by the full retained complement. -/
lemma program_maskedProduct {width : Nat} (placement : WireSubsystem source target)
    (sourceOnto : Function.Surjective source.encode)
    (targetOnto : Function.Surjective target.encode)
    (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (positions : Fin width → Fin source.width) (mask : Fin width → Bool)
    (body : UnitaryCircuit AlgorithmGate.model oracles
      (QubitLayout.canonical source.width).toQuantum)
    (environment : oracles.Interpretation)
    (actual : body.matrix environment =
      Gate.maskedProduct (QubitLayout.canonical source.width).toQuantum
        oracles operator positions (fun _ => rfl) mask environment) :
    (placement.program sourceOnto targetOnto body).matrix environment =
      Gate.maskedProduct (QubitLayout.canonical target.width).toQuantum
        oracles operator (fun index => placement.wires (positions index))
        (fun _ => rfl) mask environment := by
  let fullPlacement := placement.full sourceOnto targetOnto
  let prefixEmbedding := UnitaryCircuit.binaryPrefixEmbedding source.width placement.complementWidth
  refine (UnitaryCircuit.placeAt_matrix
    (FullPlacement.sourceLayout (source := placement.paddedEncoding))
    (FullPlacement.targetLayout (target := target)) fullPlacement.position fullPlacement.dimensions
    (UnitaryCircuit.onBinaryPrefix placement.complementWidth body) environment).trans ?_
  change UnitaryCircuit.operatorAt _ _ fullPlacement.position fullPlacement.dimensions
    (prefixEmbedding.liftOperator (body.matrix environment)) = _
  refine (congrArg (fun operation => UnitaryCircuit.operatorAt
    (FullPlacement.sourceLayout (source := placement.paddedEncoding))
    (FullPlacement.targetLayout (target := target)) fullPlacement.position fullPlacement.dimensions
    (prefixEmbedding.liftOperator operation)) actual).trans ?_
  refine (congrArg (UnitaryCircuit.operatorAt
    (FullPlacement.sourceLayout (source := placement.paddedEncoding))
    (FullPlacement.targetLayout (target := target)) fullPlacement.position fullPlacement.dimensions)
    (Gate.maskedProduct_embedding prefixEmbedding oracles operator positions (fun _ => rfl)
      mask environment)).trans ?_
  refine (Gate.maskedProduct_operatorAt
    (FullPlacement.sourceLayout (source := placement.paddedEncoding))
    (FullPlacement.targetLayout (target := target)) fullPlacement.position fullPlacement.dimensions
    oracles operator (fun index => Fin.castAdd placement.complementWidth (positions index))
    (fun _ => rfl) mask environment).trans ?_
  apply Gate.maskedProduct_congr
  intro index
  change (placement.full sourceOnto targetOnto).mappedWire
    (Fin.castAdd placement.complementWidth (positions index)) = placement.wires (positions index)
  have completed : (placement.full sourceOnto targetOnto).mappedWire
      (Fin.castAdd placement.complementWidth (positions index)) =
    placement.completedWires (Fin.castAdd placement.complementWidth (positions index)) := by
    apply Fin.ext
    exact dite_eq_left (Fin.castAdd placement.complementWidth (positions index)).isLt
  exact completed.trans (placement.completedWires_source (positions index))

end

end QuantumAlg.EncodedBit.WireSubsystem
