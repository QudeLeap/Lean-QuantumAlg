/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Size.Scan
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Initialization
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Quadratic.Guard
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.SourcePair
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Independent syntax allowance for the original fixed-modulus batch recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N additionalMembers : Nat}

private def originalSetupSize (N : Nat) : Nat :=
  Modular.NativePower.fixedModulusCodeSize (modulusBits N) (modulusBits N) +
    8 * modulusBits N + 10

private lemma originalSetup_size (input : Input N)
    (refs : LatticeCandidateModularSetup.Refs ctx N) :
    (LatticeCandidateModularSetup.setupInto (model := model) input refs).size =
      originalSetupSize N := by
  simp only [LatticeCandidateModularSetup.setupInto, LatticeCandidateModularSetup.prepareInto,
    LatticeCandidateModularSetup.modulusInto, LatticeCandidateModularSetup.exponentInto,
    LatticeCandidateModularSetup.powerInto, Circuit.circuit_seq_size, BitWord.instruction,
    Circuit.circuit_classical_size, ConstantWord.constantWord_size, Modular.NativePower.into_size,
    originalSetupSize]
  omega

private def originalPairSize (N : Nat) : Nat :=
  12 * measurementBits N + 1012 + originalSetupSize N +
    originalScanSize (LatticePairCandidateRecovery.Width N) (modulusBits N)

private lemma originalPair_size (input : Input N) (refs : LatticePairFactorRecovery.Refs ctx N) :
    (LatticePairReusableRecovery.into (model := model) input refs).size = originalPairSize N := by
  have constants :
      (LatticeCandidateConstants.loadInto (model := model) (shortLogBits N)
        refs.pair.constants).size = 8 := runtimeCandidateConstants_size _ _
  have scan : (LatticeCandidateScanInitialized.initializedScanInto
      (model := model) (m := shortLogBits N) (ell := tradeoffBits N) input refs.pair.scan).size =
      originalScanSize (LatticePairCandidateRecovery.Width N) (modulusBits N) :=
    originalScan_size (m := shortLogBits N) (ell := tradeoffBits N) input refs.pair.scan
  simp only [LatticePairReusableRecovery.into, LatticePairFactorRecovery.into,
    LatticePairCandidateRecovery.pairCandidateRecoveryInto,
    LatticePairCandidateRecovery.pairCandidatePrefix, LatticePairCandidateRecovery.sharedInto,
    Circuit.circuit_seq_size, runtimePairReset_size, quadraticGuard_size, savedTarget_size,
    constants, originalSetup_size, scan, originalPairSize]
  omega

private def originalPairFoldSize (N additionalMembers : Nat) : Nat :=
  1 + LatticePairRecoveryFold.PairCount additionalMembers * (originalPairSize N + 1)

private lemma originalPairFold_size_le (input : Input N)
    (refs : LatticePairRecoveryFold.Refs ctx N additionalMembers) :
    (LatticePairRecoveryFold.into (model := model) input refs).size ≤
      originalPairFoldSize N additionalMembers := by
  unfold LatticePairRecoveryFold.into originalPairFoldSize
  apply Circuit.forRange_size_le
  intro index
  exact (originalPair_size input (refs.pair index)).le

private lemma originalEarlySeed_size (parameter : CInputRef ctx (ParameterShape N))
    (refs : LatticeEarlyFactorSeed.Refs ctx N) :
    (LatticeEarlyFactorSeed.into (model := model) parameter refs).size = 11 := by
  simp only [LatticeEarlyFactorSeed.into, Circuit.circuit_seq_size, BitWord.instruction,
    Circuit.circuit_classical_size, candidateSelector_size]

private lemma originalSharedInitialization_size (input : Input N)
    (refs : LatticeSharedQuadraticInitialization.Refs ctx N) :
    (LatticeSharedQuadraticInitialization.into (model := model) input refs).size =
      originalSetupSize N + 8 := by
  have quadratic : (QuadraticScratchInitialization.into (model := model)
    (LatticeSharedQuadraticInitialization.modulusSource refs) refs.quadratic).size = 7 := rfl
  rw [LatticeSharedQuadraticInitialization.into, Circuit.circuit_seq_size,
    originalSetup_size, quadratic]
  omega

private def originalRecoveryBodySize (N additionalMembers : Nat) : Nat :=
  originalSetupSize N + 25 + originalPairFoldSize N additionalMembers

private lemma originalRecoveryBody_size_le {topCtx inner : RuntimeCtx model.kind}
    (input : Input N)
    (refs : LatticeBatchRecoveryWorkspaceBody.Refs ctx topCtx inner N additionalMembers) :
    (LatticeBatchRecoveryWorkspaceBody.into (model := model) input refs).size ≤
      originalRecoveryBodySize N additionalMembers := by
  let endpoint := LatticeBatchRecoveryWorkspaceBody.endpointRefs refs
  have initialized := originalSharedInitialization_size (model := model) input
    (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs)
  have seed := originalEarlySeed_size (model := model) endpoint.tail.parameter endpoint.tail.seed
  have fold := originalPairFold_size_le (model := model) input endpoint.tail.fold
  have transferred : (LatticeBatchRecoveryOutput.into (model := model) endpoint.output).size = 3 :=
    rfl
  change (1 + (LatticeSharedQuadraticInitialization.into (model := model) input
      (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs)).size +
      (1 + (1 + (LatticeEarlyFactorSeed.into (model := model) endpoint.tail.parameter
        endpoint.tail.seed).size + (LatticePairRecoveryFold.into (model := model) input
          endpoint.tail.fold).size) +
        (LatticeBatchRecoveryOutput.into (model := model) endpoint.output).size)) ≤ _
  rw [initialized, seed, transferred]
  unfold originalRecoveryBodySize
  omega

/-- Count every original allocation, literal initialization and complete finite recovery pair. -/
def originalRecoverySizeLimit (N additionalMembers : Nat) : Nat :=
  recoveryWorkspaceCount N + originalRecoveryBodySize N additionalMembers

lemma originalInto_size_le (input : Input N)
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) :
    (into (model := model) ctx input parameter terminals result).size ≤
      originalRecoverySizeLimit N additionalMembers := by
  apply batchWorkspaces_size_le
  intro topCtx inner top _ topTransport _ cells pairTransport _
  exact originalRecoveryBody_size_le input
    (bodyRefs parameter terminals result top topTransport cells pairTransport)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
