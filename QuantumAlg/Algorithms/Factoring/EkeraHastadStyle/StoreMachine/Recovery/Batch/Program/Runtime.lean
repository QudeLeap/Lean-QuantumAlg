/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Workspace.Body.Runtime

/-! # Allocated fixed batch recovery from a borrowed modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine

open Execution ClassicalWorkspace ClassicalRoutines
noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N additionalMembers sourceWidth : Nat}

/-- The scoped recovery code depends on physical reads and declared widths. -/
abbrev runtimeCode (ctx : RuntimeCtx model.kind)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) : Circuit model ctx ctx :=
  LatticeBatchRecoveryWorkspace.withWorkspaces ctx N fun
    top _topDistinct topTransport _topSeparated cells pairTransport _certificates =>
      LatticeBatchRecoveryWorkspaceBody.runtimeInto modulus
        (bodyRefs parameter terminals result top topTransport cells pairTransport)

/-- A proof input supplies the correctness statement for this same fixed recovery code. -/
def runtimeInto (ctx : RuntimeCtx model.kind) (_input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) : Circuit model ctx ctx :=
  runtimeCode ctx modulus parameter terminals result

private def RuntimePost (input : Input N) (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (before after : Store ctx) : Prop :=
  CallerFrame result before after ∧
    ((before.read modulus).toNat = N →
      ∀ sample, InitialConditions input sample before parameter →
        after.read (FirstAccepted.cellRead result) = batchValue sample terminals before)

private lemma runtimeRecord_exists (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) :
    ∃ record : Store ctx → Store ctx ×
        (runtimeInto ctx input modulus parameter terminals result).Path,
      (∀ (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
        (state : State ctx Reference (model.HiddenState × History)),
        (runtimeInto ctx input modulus parameter terminals result).execute
          environment Reference state = state.mapClassical (fun entry =>
            let actual := record entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2))))) ∧
      ∀ before, RuntimePost input modulus parameter terminals result before (record before).1 := by
  unfold runtimeInto
  apply LatticeBatchRecoveryWorkspace.withWorkspaces_actualRecord_initialized_post
  intro topCtx inner top topDistinct topTransport topSeparated cells pairTransport certificates
  let refs := bodyRefs parameter terminals result top topTransport cells pairTransport
  have separation : LatticeBatchRecoveryWorkspaceBody.Separation refs :=
    ⟨topDistinct, topSeparated, certificates⟩
  refine ⟨LatticeBatchRecoveryWorkspaceBody.runtimeStep modulus refs,
    (fun environment => LatticeBatchRecoveryWorkspaceBody.runtimeInto_execute
      (environment := environment) modulus refs), ?_⟩
  intro before topInitialized _scratchInitialized
  let transport := topTransport.compose pairTransport
  let actual := (LatticeBatchRecoveryWorkspaceBody.runtimeStep modulus refs before).1
  have reads : transport.ReadsAs (transport.restrict before) before :=
    transport.workspaceTransport_restrict_readsAs before
  have afterReads : transport.ReadsAs (transport.restrict actual) actual :=
    transport.workspaceTransport_restrict_readsAs actual
  constructor
  · intro shape other avoids
    have deepAvoids : refs.result.key ∉ (transport.liftInput other).storageKeys := by
      simpa only [refs, bodyRefs, Transport.liftWrite_key, Transport.liftInput_storageKeys]
        using avoids
    exact (afterReads other).symm.trans
      ((LatticeBatchRecoveryWorkspaceBody.runtimeInto_callerFrame modulus refs before _
        (LatticeBatchRecoveryWorkspaceBody.callerFrame_of_rootInput refs separation other
          deepAvoids)).trans (reads other))
  · intro modulusValue sample initial
    have deepModulus := (congrArg CShape.Value.toNat (reads modulus)).trans modulusValue
    have parameterStored := (reads parameter).trans initial.parameterValue
    have initialized := bodyInitial input sample refs before parameterStored topInitialized
    have agreement := LatticeBatchRecoveryWorkspaceBody.runtimeStep_store_agrees input modulus refs
      separation before deepModulus
    have output := (LatticeBatchRecoveryWorkspaceBody.into_correct input sample refs separation
      before initialized).output
    exact (afterReads (FirstAccepted.cellRead result)).symm.trans
      ((congrArg (fun store => store.read (FirstAccepted.cellRead refs.result)) agreement).trans
        (output.trans (bodyValue_restrict sample refs before)))

/-- The path is the real allocator record from the complete incoming store. -/
def runtimeStep (input : Input N) (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) :
    Store ctx → Store ctx × (runtimeInto ctx input modulus parameter terminals result).Path :=
  Classical.choose (runtimeRecord_exists input modulus parameter terminals result)

/-- Allocated execution uses exactly the selected real record for every reference block. -/
lemma runtimeInto_execute (input : Input N) (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto ctx input modulus parameter terminals result).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep input modulus parameter terminals result entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  (Classical.choose_spec (runtimeRecord_exists input modulus parameter terminals result)).1
    environment Reference state

/-- Recovery preserves every original read disjoint from the result. -/
lemma runtimeInto_callerFrame (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) (before : Store ctx) :
    CallerFrame result before (runtimeStep input modulus parameter terminals result before).1 :=
  ((Classical.choose_spec (runtimeRecord_exists input modulus parameter terminals result)).2
    before).1

/-- On the original actual input domain the result is the same original shaped batch value. -/
lemma runtimeInto_correct (input : Input N) (sample : Fin (2 ^ residueSamplingBits N))
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (parameter : CInputRef ctx (ParameterShape N))
    (terminals : LatticePairRecoveryBatch.Terminals ctx N additionalMembers)
    (result : CWriteRef ctx (LatticeBatchRecoveryOutput.OutputShape N)) (before : Store ctx)
    (modulusValue : (before.read modulus).toNat = N)
    (initial : InitialConditions input sample before parameter) :
    Relation sample terminals result before
      (runtimeStep input modulus parameter terminals result before).1 :=
  ⟨((Classical.choose_spec (runtimeRecord_exists input modulus parameter terminals result)).2
    before).2 modulusValue sample initial,
    runtimeInto_callerFrame input modulus parameter terminals result before⟩

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeFixedBatchRecoveryMachine
