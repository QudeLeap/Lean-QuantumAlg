/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Fold.Runtime

/-! # Original early factor seeding and actual borrowed-modulus pair fold -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryTail

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth additionalMembers : Nat}

/-- The original early factor remains the initial selection for all actual pair attempts. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) : Circuit model ctx ctx :=
  (LatticeEarlyFactorSeed.into refs.parameter refs.seed).seq
    (LatticePairRecoveryFold.runtimeInto modulus refs.fold)

def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord (LatticeEarlyFactorSeed.into refs.parameter refs.seed)
    (LatticePairRecoveryFold.runtimeInto modulus refs.fold)
    (LatticeEarlyFactorSeed.step refs.parameter refs.seed)
    (LatticePairRecoveryFold.runtimeStep modulus refs.fold) before

lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticeEarlyFactorSeed.into_execute refs.parameter refs.seed)
    (LatticePairRecoveryFold.runtimeInto_execute modulus refs.fold) Reference state

lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (before : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (LatticePairRecoveryFold.runtimeInto_callerFrame modulus refs.fold _ other free.fold).trans
    (LatticeEarlyFactorSeed.into_callerFrame refs.parameter refs.seed before other free.seed)

lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N additionalMembers) (separation : Separation refs)
    (before : Store ctx) (free : CallerFrameAvoids refs modulus)
    (stored : (before.read modulus).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 = (step input refs before).1 := by
  have modulusAfter := LatticeEarlyFactorSeed.into_callerFrame (model := model)
    refs.parameter refs.seed before modulus free.seed
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, step_store]
  exact LatticePairRecoveryFold.runtimeStep_store_agrees input modulus refs.fold separation.fold
    _ free.fold ((congrArg CShape.Value.toNat modulusAfter).trans stored)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeBatchRecoveryTail
