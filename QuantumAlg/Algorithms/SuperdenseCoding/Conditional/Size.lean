/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.Program
import all QuantumAlg.Components.Gates.ClassicalMask.Partition.Size
import all QuantumAlg.Components.Gates.ClassicalMask.Native.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition

/-! # Static size of the paid message instructions, both arms, and actual readouts -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution Gate Gate.ClassicalMask UnitaryCircuit

private lemma resultCellMask_size (count : Nat) (gate : UnitaryOperator (Qubits 1)) :
    (resultCellMask count gate).size = 6 * count + 3 := by
  rw [nativePartition_size, Tree.native_size, maskPartition_tree_code_size]
  simp only [resultControlLeaves, roleLeavesOfForm, List.length_ofFn]
  omega

private lemma resultCellLayer_size (count : Nat) (second : Bool)
    (gate : UnitaryOperator (Qubits 1)) :
    (outcomeEncodingLayer count second gate).size = 8 * count + 5 := by
  let copy := fun index : Fin count =>
    binaryCopy (encoderSource count second index) (encoderSlot count index)
  have exactLoad := Circuit.forRange_size count copy
  have each (index : Fin count) : (copy index).size = 1 := rfl
  have copiesTotal : (∑ index : Fin count, (copy index).size) = count := by
    simp [each]
  change (loadEncoderSlots count second).size = _ at exactLoad
  change 1 + (loadEncoderSlots count second).size + (resultCellMask count gate).size = _
  rw [exactLoad, copiesTotal, resultCellMask_size]
  omega

private lemma binary_size {leftWidth rightWidth : Nat}
    (left : UnitaryCircuit AlgorithmGate.model .empty
      (QuantumSignature.qubits leftWidth).canonicalPlacement.layout)
    (right : UnitaryCircuit AlgorithmGate.model .empty
      (QuantumSignature.qubits rightWidth).canonicalPlacement.layout) :
    (parallelBinary left right).size = 1 + left.size + right.size := by
  rw [parallelBinary, unitaryCircuit_parallel_size, unitaryCircuit_relabel_size]

private lemma decodeWord_size (count : Nat) : (decoderWord count).size = 4 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count previous =>
    have grow := binary_size (leftWidth := width count) (rightWidth := 2)
      (decoderWord count) decodingWord
    have fixed : decodingWord.size = 3 := rfl
    exact grow.trans (by rw [previous, fixed]; omega)

private lemma decoder_size (count : Nat) : (executeDecoder count).size = 4 * count + 3 := by
  rw [executeDecoder, Circuit.circuit_unitary_size, placedDecoder, unitaryOfEqualWires,
    unitaryCircuit_embed_size, decodeWord_size]
  omega

/-- Count every retained classical copy and both stored arms at each physical Alice wire. -/
private lemma nativeCode_size (count : Nat) : (nativeCode count).size = 24 * count + 17 := by
  have measured : (nativeReadouts count).size = 4 * count + 1 := by
    rw [nativeReadouts, Circuit.measurementSequence_size, readouts, QubitReadouts.readouts,
      List.length_ofFn, width_eq]
    omega
  change 1 + (1 + (outcomeEncodingLayer count false XOp).size +
    (1 + (outcomeEncodingLayer count true ZOp).size + (executeDecoder count).size)) +
      (nativeReadouts count).size = _
  rw [resultCellLayer_size, resultCellLayer_size, decoder_size, measured]
  omega

end

end QuantumAlg.SuperdenseCoding.Execution
