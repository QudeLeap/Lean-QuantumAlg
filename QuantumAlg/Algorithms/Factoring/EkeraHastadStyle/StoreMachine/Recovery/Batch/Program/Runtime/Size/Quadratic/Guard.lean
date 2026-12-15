/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Quadratic
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Quadratic.Program.Guarded

/-! # Both actual factor candidates, their selection branches and guard -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines ClassicalRoutines.NumberTheory

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

private lemma factorCheck_size (refs : QuadraticCandidateCheck.TotalRefs ctx width) :
    (QuadraticCandidateCheck.into (model := model) refs).size = 13 := by
  have positive : (QuadraticCandidateCheck.positiveInto (model := model)
    refs.positiveCheck).size = 9 := rfl
  simp only [QuadraticCandidateCheck.into, QuadraticCandidateCheck.chooseInto,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size, BitWord.instruction,
    Circuit.circuit_classical_size, positive]

private lemma candidateSelector_size (inputs : FirstAccepted.Inputs ctx width)
    (refs : FirstAccepted.Refs ctx width) :
    (FirstAccepted.circuit (model := model) inputs refs).size = 9 := by
  rw [FirstAccepted.circuit, Circuit.circuit_seq_size, FirstAccepted.conditionalCopy,
    Circuit.circuit_ifBit_size]
  rfl

private lemma checkedCandidate_size (refs : QuadraticCandidateSelect.Refs ctx width) :
    (QuadraticCandidateSelect.into (model := model) refs).size = 23 := by
  simp only [QuadraticCandidateSelect.into, Circuit.circuit_seq_size, factorCheck_size,
    candidateSelector_size]

private lemma quadraticMachine_size (refs : QuadraticRecoveryMachine.Refs ctx width) :
    (QuadraticRecoveryMachine.into (model := model) refs).size = 99 := by
  simp only [QuadraticRecoveryMachine.into, Circuit.circuit_seq_size,
    quadraticCandidates_size, QuadraticCandidatePairSelect.into, checkedCandidate_size]

/-- Size counts the guard's identity arm and both stored branches of each actual check. -/
lemma quadraticGuard_size (refs : QuadraticRecoveryGuarded.Refs ctx width) :
    (QuadraticRecoveryGuarded.into (model := model) refs).size = 109 := by
  have reset : (QuadraticRecoveryReset.into (model := model) refs.quadratic).size = 7 := rfl
  simp only [QuadraticRecoveryGuarded.into, QuadraticRecoveryGuarded.chooseInto,
    Circuit.circuit_seq_size, Circuit.circuit_ifBit_size, Circuit.circuit_id_size,
    quadraticMachine_size, reset]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
