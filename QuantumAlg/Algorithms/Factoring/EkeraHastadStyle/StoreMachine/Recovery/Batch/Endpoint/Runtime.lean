/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Tail.Runtime

/-! # The complete borrowed-modulus batch and its original shaped factor output -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryEndpoint

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth additionalMembers : Nat}

/-- The actual borrowed-modulus tail feeds the original factor packer. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) : Circuit model ctx ctx :=
  (LatticeBatchRecoveryTail.runtimeInto modulus refs.tail).seq
    (LatticeBatchRecoveryOutput.into refs.output)

def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord (LatticeBatchRecoveryTail.runtimeInto modulus refs.tail)
    (LatticeBatchRecoveryOutput.into refs.output)
    (LatticeBatchRecoveryTail.runtimeStep modulus refs.tail)
    (LatticeBatchRecoveryOutput.step refs.output) before

lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticeBatchRecoveryTail.runtimeInto_execute modulus refs.tail)
    (LatticeBatchRecoveryOutput.into_execute refs.output) Reference state

lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (LatticeBatchRecoveryOutput.into_callerFrame refs.output _ other free.output).trans
    (LatticeBatchRecoveryTail.runtimeInto_callerFrame modulus refs.tail before other free.tail)

lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (separation : Separation refs)
    (before : Store ctx) (free : LatticeBatchRecoveryTail.CallerFrameAvoids refs.tail modulus)
    (stored : (before.read modulus).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 = (step input refs before).1 := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, step_store,
    LatticeBatchRecoveryTail.runtimeStep_store_agrees input modulus refs.tail separation.tail
      before free stored]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryEndpoint
