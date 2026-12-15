/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Depth
import all QuantumAlg.Components.Classical.NumberTheory.GCD.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static syntax through the actual truncated discriminant and square-root loop -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

noncomputable section

open Execution ClassicalRoutines.NumberTheory

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

private lemma natural_subtraction_size (refs : NatSub.Refs ctx width) :
    (NatSub.into (model := model) refs).size = 5 := by
  simp only [NatSub.into, Circuit.circuit_seq_size, NatSub.selectedInto,
    Circuit.circuit_ifBit_size]
  rfl

private lemma squareRoot_round_size (input : CInputRef ctx (.unsignedWord (width + width)))
    (refs : IntegerSqrt.Refs ctx width) :
    (IntegerSqrt.roundInto (model := model) input refs).size = 13 := by
  simp only [IntegerSqrt.roundInto, IntegerSqrt.roundPrefixInto, IntegerSqrt.rootInto,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size,
    BitWord.instruction, Circuit.circuit_classical_size]

private lemma squareRoot_size (refs : NatSqrt.Refs ctx width) :
    (NatSqrt.into (model := model) refs).size = 27 := by
  have start : (NatSqrt.initializeInto (model := model) refs).size = 10 := rfl
  have finish : (NatSqrt.finishInto (model := model) refs).size = 1 := rfl
  rw [NatSqrt.into, Circuit.circuit_seq_size, start, NatSqrt.refineInto,
    Circuit.circuit_seq_size, finish, NatSqrt.roundsInto, Circuit.circuit_iterate_size,
    squareRoot_round_size]

private lemma discriminant_size (refs : QuadraticPrefix.Refs ctx width) :
    (QuadraticPrefix.discriminantInto (model := model) refs).size = 11 := by
  have prepare : (QuadraticPrefix.prepareInto (model := model) refs).size = 5 := rfl
  rw [QuadraticPrefix.discriminantInto, Circuit.circuit_seq_size, prepare, natural_subtraction_size]

private lemma quadraticPrefix_size (refs : QuadraticPrefix.Refs ctx width) :
    (QuadraticPrefix.into (model := model) refs).size = 39 := by
  rw [QuadraticPrefix.into, Circuit.circuit_seq_size, discriminant_size, squareRoot_size]

private lemma quadraticSuffix_size (refs : QuadraticCandidates.Refs ctx width) :
    (QuadraticCandidates.suffixInto (model := model) refs).size = 11 := by
  simp only [QuadraticCandidates.suffixInto, Circuit.circuit_seq_size,
    natural_subtraction_size, BitWord.instruction, Circuit.circuit_classical_size]

/-- Count both subtraction arms and the stored body of the actual square-root iterator. -/
lemma quadraticCandidates_size (refs : QuadraticCandidates.Refs ctx width) :
    (QuadraticCandidates.into (model := model) refs).size = 51 := by
  rw [QuadraticCandidates.into, Circuit.circuit_seq_size,
    quadraticPrefix_size, quadraticSuffix_size]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
