/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Reusable.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Pair.Candidate.Program.Runtime

/-! # The complete reusable pair operation reads the caller's modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairFactorRecovery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth : Nat}

/-- Run the actual stored-modulus pair candidate pipeline and original quadratic guard. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) : Circuit model ctx ctx :=
  (LatticePairCandidateRecovery.runtimeInto modulus refs.pair).seq
    (QuadraticRecoveryGuarded.into refs.quadratic)

def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord (LatticePairCandidateRecovery.runtimeInto modulus refs.pair)
    (QuadraticRecoveryGuarded.into refs.quadratic)
    (LatticePairCandidateRecovery.runtimeStep modulus refs.pair)
    (QuadraticRecoveryGuarded.step refs.quadratic) before

lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticePairCandidateRecovery.runtimeInto_execute modulus refs.pair)
    (QuadraticRecoveryGuarded.into_execute refs.quadratic) Reference state

lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : Refs ctx N) (before : Store ctx) {shape : CShape} (other : CInputRef ctx shape)
    (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (QuadraticRecoveryGuarded.into_callerFrame refs.quadratic _ other free.quadratic).trans
    (LatticePairCandidateRecovery.runtimeInto_callerFrame modulus refs.pair before other free.pair)

lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth)) (refs : Refs ctx N)
    (separation : Separation refs) (before : Store ctx) (free : CallerFrameAvoids refs modulus)
    (stored : (before.read modulus).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 = (step input refs before).1 := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, step_store,
    LatticePairCandidateRecovery.runtimeStep_store_agrees input modulus refs.pair
      separation.pair before free.pair stored]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairFactorRecovery

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairReusableRecovery

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {N sourceWidth : Nat}

/-- Run the original paid reset and execute the recovered candidate using the actual modulus. -/
def runtimeInto (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) : Circuit model ctx ctx :=
  (LatticePairRecoveryReset.into refs).seq (LatticePairFactorRecovery.runtimeInto modulus refs)

def runtimeStep (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) modulus refs).Path :=
  Circuit.sequenceStoreRecord (LatticePairRecoveryReset.into refs)
    (LatticePairFactorRecovery.runtimeInto modulus refs)
    (LatticePairRecoveryReset.step refs)
    (LatticePairFactorRecovery.runtimeStep modulus refs) before

lemma runtimeInto_execute (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto modulus refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let actual := runtimeStep (model := model) modulus refs entry.1
        (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_sequenceStoreRecord (environment := environment) _ _ _ _
    (LatticePairRecoveryReset.into_execute refs)
    (LatticePairFactorRecovery.runtimeInto_execute modulus refs) Reference state

lemma runtimeInto_callerFrame (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) (before : Store ctx) {shape : CShape}
    (other : CInputRef ctx shape) (free : CallerFrameAvoids refs other) :
    (runtimeStep (model := model) modulus refs before).1.read other = before.read other := by
  rw [runtimeStep, Circuit.sequenceStoreRecord_store]
  exact (LatticePairFactorRecovery.runtimeInto_callerFrame modulus refs _ other
    free.recovery).trans (LatticePairRecoveryReset.into_callerFrame refs before other free.reset)

lemma runtimeStep_store_agrees (input : Input N)
    (modulus : CInputRef ctx (.unsignedWord sourceWidth))
    (refs : LatticePairFactorRecovery.Refs ctx N) (separation : Separation refs)
    (before : Store ctx) (free : CallerFrameAvoids refs modulus)
    (stored : (before.read modulus).toNat = N) :
    (runtimeStep (model := model) modulus refs before).1 = (step input refs before).1 := by
  have modulusAfter := LatticePairRecoveryReset.into_callerFrame refs before modulus free.reset
  rw [runtimeStep, Circuit.sequenceStoreRecord_store, step_store]
  exact LatticePairFactorRecovery.runtimeStep_store_agrees input modulus refs separation.recovery
    _ free.recovery ((congrArg CShape.Value.toNat modulusAfter).trans stored)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticePairReusableRecovery
