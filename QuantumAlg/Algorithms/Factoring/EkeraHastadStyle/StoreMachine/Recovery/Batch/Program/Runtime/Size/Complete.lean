/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Initialization
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Quadratic.Guard
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scan
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Size.SourcePair

/-! # Independent syntax allowance for the complete actual borrowed-modulus recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {N sourceWidth additionalMembers : Nat}

private def runtimePairSizeLimit (N : Nat) : Nat :=
  12 * measurementBits N + 1022 + Modular.NativePower.Runtime.codeSize (modulusBits N) +
    runtimeScanSizeLimit (LatticePairCandidateRecovery.Width N)

private lemma runtimePair_size (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) :
    (LatticePairReusableRecovery.runtimeInto (model := model) modulus refs).size ≤
      runtimePairSizeLimit N := by
  have constants :
      (LatticeCandidateConstants.loadInto (model := model) (shortLogBits N)
        refs.pair.constants).size = 8 := runtimeCandidateConstants_size _ _
  have scan := runtimeScan_size (model := model) refs.pair.scan
  simp only [LatticePairReusableRecovery.runtimeInto, LatticePairFactorRecovery.runtimeInto,
    LatticePairCandidateRecovery.runtimeInto, LatticePairCandidateRecovery.runtimePrefixInto,
    LatticePairCandidateRecovery.runtimeSharedInto, Circuit.circuit_seq_size, runtimePairReset_size,
    quadraticGuard_size, savedTarget_size, constants, runtimeSetup_size, runtimePairSizeLimit,
    Modular.NativePower.Runtime.codeSize, Modular.NativePower.Runtime.Borrowed.codeSize]
  omega

private def pairFoldSizeLimit (N additionalMembers : Nat) : Nat :=
  1 + LatticePairRecoveryFold.PairCount additionalMembers * (runtimePairSizeLimit N + 1)

private lemma runtimePairFold_size_le (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairRecoveryFold.Refs ctx N additionalMembers) :
    (LatticePairRecoveryFold.runtimeInto (model := model) modulus refs).size ≤
      pairFoldSizeLimit N additionalMembers := by
  unfold LatticePairRecoveryFold.runtimeInto pairFoldSizeLimit
  apply Circuit.forRange_size_le
  intro index
  exact runtimePair_size modulus (refs.pair index)

private lemma earlySeed_size (parameter : CInputRef ctx (ParameterShape N))
    (refs : LatticeEarlyFactorSeed.Refs ctx N) :
    (LatticeEarlyFactorSeed.into (model := model) parameter refs).size = 11 := by
  simp only [LatticeEarlyFactorSeed.into, Circuit.circuit_seq_size,
    BitWord.instruction, Circuit.circuit_classical_size, candidateSelector_size]

private def runtimeRecoveryBodySizeLimit (N additionalMembers : Nat) : Nat :=
  35 + Modular.NativePower.Runtime.codeSize (modulusBits N) +
    pairFoldSizeLimit N additionalMembers

private lemma runtimeRecoveryBody_size_le {topCtx inner : RuntimeCtx model.kind}
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticeBatchRecoveryWorkspaceBody.Refs ctx topCtx inner N additionalMembers) :
    (LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus refs).size ≤
      runtimeRecoveryBodySizeLimit N additionalMembers := by
  let stored := LatticeBatchRecoveryWorkspaceBody.liveModulus refs modulus
  let endpoint := LatticeBatchRecoveryWorkspaceBody.endpointRefs refs
  have initialized := runtimeSharedInitialization_size (model := model) stored
    (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs)
  have seed := earlySeed_size (model := model) endpoint.tail.parameter endpoint.tail.seed
  have fold := runtimePairFold_size_le (model := model) stored endpoint.tail.fold
  have transferred : (LatticeBatchRecoveryOutput.into (model := model) endpoint.output).size =
      3 := rfl
  change (1 + (LatticeSharedQuadraticInitialization.runtimeInto (model := model) stored
      (LatticeBatchRecoveryWorkspaceBody.initializationRefs refs)).size +
      (1 + (1 + (LatticeEarlyFactorSeed.into (model := model) endpoint.tail.parameter
        endpoint.tail.seed).size +
        (LatticePairRecoveryFold.runtimeInto (model := model) stored endpoint.tail.fold).size) +
        (LatticeBatchRecoveryOutput.into (model := model) endpoint.output).size)) ≤ _
  rw [initialized, seed, transferred]
  unfold runtimeRecoveryBodySizeLimit Modular.NativePower.Runtime.codeSize
    Modular.NativePower.Runtime.Borrowed.codeSize
  omega

/-- The budget includes the actual allocation, shared setup, pair scan and terminal packing. -/
def runtimeRecoverySizeLimit (N additionalMembers : Nat) : Nat :=
  recoveryWorkspaceCount N + runtimeRecoveryBodySizeLimit N additionalMembers

lemma runtimeInto_size_le (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) :
    (runtimeInto (model := model) ctx input modulus parameter terminals result).size ≤
      runtimeRecoverySizeLimit N additionalMembers := by
  unfold runtimeInto runtimeCode runtimeRecoverySizeLimit
  refine batchWorkspaces_size_le ctx N (runtimeRecoveryBodySizeLimit N additionalMembers)
    (fun top _ topTransport _ cells pairTransport _ =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto (model := model) modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport)) ?_
  intro _ _ top _ topTransport _ cells pairTransport _
  exact runtimeRecoveryBody_size_le modulus
    (bodyRefs parameter terminals result top topTransport cells pairTransport)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
