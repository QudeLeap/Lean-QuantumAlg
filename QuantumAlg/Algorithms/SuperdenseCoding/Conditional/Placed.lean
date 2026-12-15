/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Physical
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.ResultCell.Encoding
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Word
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

/-! # Original Bell-pair placement for the two paid layers and the fixed decoder -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate UnitaryCircuit

private def placedDecoder (count : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty (context count).quantumLayout :=
  unitaryOfEqualWires _ _ (context_wires count) (decoderWord count)

private def placedPauliWord (gate : UnitaryOperator (Qubits 1)) (count : Nat)
    (mask : Fin count → Bool) :
    UnitaryCircuit AlgorithmGate.model .empty (context count).quantumLayout :=
  unitaryOfEqualWires _ _ (context_wires count) (pauliWord gate count mask)

private lemma placedPauliWord_matrix (gate : UnitaryOperator (Qubits 1)) (count : Nat)
    (mask : Fin count → Bool) (environment : controlledModel.Environment) :
    (placedPauliWord gate count mask).matrix environment.quantum =
      selectedPhysicalProduct (aliceWires count)
        (fun index => position_dimension count (wireIndex index 0)) gate environment mask := by
  unfold placedPauliWord unitaryOfEqualWires
  rw [UnitaryCircuit.embed_matrix, pauliWord_matrix, Gate.maskedProduct_embedding]
  rfl

private lemma layeredWord_matrix (count : Nat) (bits : SuperdenseMessage count)
    (environment : OracleModel.empty.Interpretation) :
    (layeredWord count bits).matrix environment = (word count bits).matrix environment := by
  have binary := layeredWord_binaryMatrix environment count bits
  unfold UnitaryCircuit.binaryMatrix at binary
  let basis := QuantumSignature.qubitsIndexEquiv (width count)
  have mapped := congrArg (UnitaryOperator.reindex basis.symm) binary
  have first := @UnitaryOperator.unitaryOperator_reindex_cancel
    (layout count).register (Qubits (width count)) basis
      ((layeredWord count bits).matrix environment)
  have second := @UnitaryOperator.unitaryOperator_reindex_cancel
    (layout count).register (Qubits (width count)) basis ((word count bits).matrix environment)
  exact first.symm.trans (mapped.trans second)

private def layeredWordOperator (count : Nat) (bits : SuperdenseMessage count)
    (environment : OracleModel.empty.Interpretation) : UnitaryOperator (layout count).register :=
  (decoderWord count).matrix environment *
    ((pauliWord ZOp count (fun index => (bits index).2)).matrix environment *
      (pauliWord XOp count (fun index => (bits index).1)).matrix environment)

private lemma layeredWord_operator_formula (count : Nat) (bits : SuperdenseMessage count)
    (environment : OracleModel.empty.Interpretation) :
    (layeredWord count bits).matrix environment = layeredWordOperator count bits environment := by
  simp only [layeredWord, layeredWordOperator, UnitaryCircuit.seq_matrix]

private def decodedPlacedOperator (count : Nat) (bits : SuperdenseMessage count)
    (environment : controlledModel.Environment) : UnitaryOperator (context count).register :=
  let layer := fun gate mask => selectedPhysicalProduct (aliceWires count)
    (fun index => position_dimension count (wireIndex index 0)) gate environment mask
  (placedDecoder count).matrix environment.quantum *
    (layer ZOp (fun index => (bits index).2) * layer XOp (fun index => (bits index).1))

/-- Paid selections and the unchanged decoder realize the original complete coherent matrix. -/
private lemma physical_layers_decode (count : Nat) (bits : SuperdenseMessage count)
    (environment : controlledModel.Environment) :
    decodedPlacedOperator count bits environment = physicalOperator count bits := by
  unfold decodedPlacedOperator
  dsimp only
  let place := basisOfEqualWires (layout count) (context count).quantumLayout
    (context_wires count)
  rw [← placedPauliWord_matrix ZOp count (fun index => (bits index).2) environment,
    ← placedPauliWord_matrix XOp count (fun index => (bits index).1) environment]
  unfold placedDecoder placedPauliWord
  rw [unitaryOfEqualWires_matrix, unitaryOfEqualWires_matrix, unitaryOfEqualWires_matrix,
    ← UnitaryOperator.unitaryOperator_reindex_mul, ← UnitaryOperator.unitaryOperator_reindex_mul]
  change UnitaryOperator.reindex place (layeredWordOperator count bits environment.quantum) =
    physicalOperator count bits
  have actual := (layeredWord_operator_formula count bits environment.quantum).symm.trans
    (layeredWord_matrix count bits environment.quantum)
  have source := congrArg (fun operator : UnitaryOperator (layout count).register =>
    @UnitaryOperator.reindex (layout count).register (context count).register place operator) actual
  exact source.trans ((unitaryOfEqualWires_matrix _ _ (context_wires count) environment.quantum
    (word count bits)).symm.trans (superdense_placed_matrix count bits environment.quantum))

end

end QuantumAlg.SuperdenseCoding.Execution
