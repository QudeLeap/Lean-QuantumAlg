/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Execution
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Power.Values
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Recovery.Native.Attempt.Correctness

/-! # The runtime checked attempt follows the raw decoder and the original group service -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalRoutines.FiniteCyclicDLP ClassicalAlgorithms.Modular
open OrderRecovery.Native

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => Geometry.model geometry G
local notation "n" => Geometry.orderWidth geometry
local notation "t" => Geometry.phaseWidth geometry

private def recoveryEnvironmentAt (quantum : geometry.oracleModel.Interpretation) :
    (m).Environment :=
  ⟨quantum, ClassicalFiniteGroupOracle.interpretation G⟩

private abbrev Entry (geometry : Geometry) (G : Type u) [Group G] [Fintype G]
    (ctx : RuntimeCtx .quantum) := Store ctx × (geometry.model G).HiddenState

private def acceptanceCode (refs : AttemptRefs ctx t) : Circuit m ctx ctx :=
  (BitWord.instruction (execution := m) (rawAcceptanceOp refs)).seq
    (BitWord.instruction (execution := m) (candidateAcceptanceOp refs))

private def recoveryAcceptanceRecord (refs : AttemptRefs ctx t)
    (entry : Entry geometry G ctx) :
    Entry geometry G ctx ×
      (acceptanceCode (G := G) (geometry := geometry) refs).Path :=
  Circuit.preserveHiddenRecord (model := m)
    (Circuit.sequenceStoreRecord
      (BitWord.instruction (execution := m) (rawAcceptanceOp refs))
      (BitWord.instruction (execution := m) (candidateAcceptanceOp refs))
      (BitWord.instructionStep (execution := m) (rawAcceptanceOp refs))
      (BitWord.instructionStep (execution := m) (candidateAcceptanceOp refs))) entry

private lemma recoveryAcceptance_executes (refs : AttemptRefs ctx t)
    (environment : (m).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((m).HiddenState × History)) :
    (acceptanceCode (G := G) (geometry := geometry) refs).execute environment Reference state =
      state.mapClassical (fun row =>
        let result := recoveryAcceptanceRecord (G := G) (geometry := geometry) refs (row.1, row.2.1)
        (result.1.1, (result.1.2, (row.2.2, result.2)))) := by
  refine (Circuit.execute_sequenceStoreRecord _ _ environment
    (BitWord.instructionStep (execution := m) (rawAcceptanceOp refs))
    (BitWord.instructionStep (execution := m) (candidateAcceptanceOp refs))
    (fun _ {_} _ input => BitWord.bitWord_instruction_execute
      (environment := environment) (execution := m) (rawAcceptanceOp refs) input)
    (fun _ {_} _ input => BitWord.bitWord_instruction_execute
      (environment := environment) (execution := m) (candidateAcceptanceOp refs) input)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

variable (inputs : Inputs geometry G ctx) (sample : CInputRef ctx (sampleShape geometry))
    (refs : AttemptRefs ctx geometry.phaseWidth) (spec : ModulusSpec geometry.phaseWidth)
    (quantum : geometry.oracleModel.Interpretation)

private def attemptCandidateRef {width : Nat} (cells : AttemptRefs ctx width) :
    CInputRef ctx (.unsignedWord width) :=
  .storage cells.candidate.toCStorageRef

private def attemptFlagRef {width : Nat} (cells : AttemptRefs ctx width) : CInputRef ctx .bit :=
  .storage cells.acceptedCandidate.toCStorageRef

/-- The complete actual checked prefix retains its persistent service, quantum reference
and chronological record. Outside the attempt keys, every caller read survives. -/
lemma recoverSampleChecks_record :
    ∃ record : Entry geometry G ctx → Entry geometry G ctx ×
        (recoverSampleChecks inputs sample refs).Path,
      (∀ (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference ((m).HiddenState × History)),
        (recoverSampleChecks inputs sample refs).execute (recoveryEnvironmentAt (G := G) quantum)
          Reference state = state.mapClassical (fun row =>
            let result := record (row.1, row.2.1)
            (result.1.1, (result.1.2, (row.2.2, result.2))))) ∧
      ∀ entry : Entry geometry G ctx,
        ∃ afterRaw afterGroup : Entry geometry G ctx,
          (∀ {shape : CShape} (read : CInputRef ctx shape),
            (∀ key ∈ attemptKeys refs, key ∉ read.storageKeys) →
            (record entry).1.1.read read = entry.1.read read) ∧
          ((entry.1.read inputs.order).toNat = spec.modulus →
            afterRaw.1 = RawRecovery.Native.exposureWrite refs.inverseSuccess refs.candidate
              refs.reconstruction entry.1
              (RawRecovery.outputCells spec (RawRecovery.Native.preparationInput
                (entry.1.read sample)))) ∧
          afterGroup = (groupCheckRecord (gates := AlgorithmGate.Ratio.model 1 (n + 1))
            (oracles := geometry.oracleModel) inputs.generator refs.powerEqualsTarget
            (attemptCandidateRef refs) inputs.target afterRaw).1 ∧
          (record entry).1.1 = (afterGroup.1.applyOp (rawAcceptanceOp refs)).applyOp
            (candidateAcceptanceOp refs) := by
  let environment := recoveryEnvironmentAt (G := G) quantum
  let rawCode := floorIntoCells (model := m) inputs.order sample refs.inverseSuccess refs.candidate
    refs.reconstruction
  let groupCode := groupCheck (gates := AlgorithmGate.Ratio.model 1 (n + 1))
    (oracles := geometry.oracleModel) inputs.generator inputs.target (attemptCandidateRef refs)
    refs.powerEqualsTarget
  let groupRecord := groupCheckRecord (gates := AlgorithmGate.Ratio.model 1 (n + 1))
    (oracles := geometry.oracleModel) inputs.generator refs.powerEqualsTarget
    (attemptCandidateRef refs) inputs.target
  obtain ⟨raw, rawEquation, rawCorrect⟩ := floorIntoCells_actualRecord spec environment inputs.order
    sample refs.inverseSuccess refs.candidate refs.reconstruction
  let accept := acceptanceCode (G := G) (geometry := geometry) refs
  let suffix := Circuit.sequenceRecord groupCode accept
    groupRecord (recoveryAcceptanceRecord (G := G) (geometry := geometry) refs)
  have suffixEquation := Circuit.execute_sequenceRecord (environment := environment) groupCode
    accept groupRecord (recoveryAcceptanceRecord (G := G) (geometry := geometry) refs)
    (groupCheck_executes inputs.generator refs.powerEqualsTarget (attemptCandidateRef refs)
      inputs.target quantum)
    (recoveryAcceptance_executes (G := G) (geometry := geometry) refs environment)
  refine ⟨Circuit.sequenceRecord rawCode (groupCode.seq accept) raw suffix,
    Circuit.execute_sequenceRecord (environment := environment) rawCode
      (groupCode.seq accept) raw suffix rawEquation suffixEquation, ?_⟩
  intro entry
  let afterRaw := (raw entry).1
  let afterGroup := (groupRecord afterRaw).1
  refine ⟨afterRaw, afterGroup, ?_, (rawCorrect entry).2, rfl, rfl⟩
  intro shape read free
  have avoidInverse := free refs.inverseSuccess.key (by simp [attemptKeys])
  have avoidCandidate := free refs.candidate.key (by simp [attemptKeys])
  have avoidReconstruction := free refs.reconstruction.key (by simp [attemptKeys])
  have avoidGroup := free refs.powerEqualsTarget.key (by simp [attemptKeys])
  have avoidRaw := free refs.rawAccepted.key (by simp [attemptKeys])
  have avoidFinal := free refs.acceptedCandidate.key (by simp [attemptKeys])
  exact (Store.read_applyOp_of_not_mem_storageKeys _ (candidateAcceptanceOp refs) read
    avoidFinal).trans ((Store.read_applyOp_of_not_mem_storageKeys _ (rawAcceptanceOp refs)
      read avoidRaw).trans ((groupCheck_keeps_read
        (gates := AlgorithmGate.Ratio.model 1 (n + 1)) (oracles := geometry.oracleModel)
        inputs.generator refs.powerEqualsTarget (attemptCandidateRef refs) inputs.target
        afterRaw read avoidGroup).trans ((rawCorrect entry).1 read avoidInverse avoidCandidate
          avoidReconstruction)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
