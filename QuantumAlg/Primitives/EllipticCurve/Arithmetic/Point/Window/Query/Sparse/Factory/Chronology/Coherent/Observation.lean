/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Effect

/-! # Effect pullback for a mathematical observation between actual instructions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

/-- Every complete output effect has an actual input effect with the same weight. -/
private abbrev PullsBack {Original Returned : Type} [Fintype Original] [Fintype Returned]
    {Input Output : Register}
    (run : ExecutionState Original Input → ExecutionState Returned Output) : Prop :=
  ∀ effects : Returned → Effect Output, ∃ pulled : Original → Effect Input,
    ∀ state, (run state).effectWeight effects = state.effectWeight pulled

private lemma PullsBack.comp
    {Original Between Returned : Type} [Fintype Original] [Fintype Between] [Fintype Returned]
    {Input Middle Output : Register}
    {first : ExecutionState Original Input → ExecutionState Between Middle}
    {last : ExecutionState Between Middle → ExecutionState Returned Output}
    (head : PullsBack first) (tail : PullsBack last) :
    PullsBack (last ∘ first) := by
  intro effects
  obtain ⟨between, after⟩ := tail effects
  obtain ⟨pulled, before⟩ := head between
  exact ⟨pulled, fun state => (after (first state)).trans (before state)⟩

private lemma pullsBack_classical {Original Returned : Type} [Fintype Original] [Fintype Returned]
    {R : Register} (decision : DecidableEq Returned) (map : Original → Returned) :
    PullsBack (fun state : ExecutionState Original R => @ExecutionState.mapClassical
      Original Returned _ _ R decision state map) :=
  fun effects => ⟨fun original => effects (map original), fun state =>
    ExecutionState.effectWeight_mapClassical_decision decision state map effects⟩

private lemma pullsBack_unitary {Record : Type} [Fintype Record] {R : Register}
    (operator : Record → UnitaryOperator R) :
    PullsBack (fun state : ExecutionState Record R => state.applyUnitary operator) :=
  fun effects => ⟨fun original => Effect.pullbackUnitary (operator original) (effects original),
    fun state => ExecutionState.effectWeight_applyUnitary state operator effects⟩

private lemma pullsBack_history {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {Old New : Type} [Fintype Old] [Fintype New] (map : Old → New) :
    PullsBack (fun state : State ctx Reference Old => state.mapHistory map) :=
  fun effects => ⟨fun record => effects (record.1, map record.2),
    fun state => State.effectWeight_mapHistory state map effects⟩

private lemma pullsBack_circuit {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    {allowAllocation : Bool} (code : Circuit model pre post allowAllocation)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Fintype History] :
    PullsBack (fun state : State pre Reference (model.HiddenState × History) =>
      code.execute environment Reference state) :=
  fun effects => ⟨code.effectPullback environment Reference effects,
    fun state => Circuit.effectWeight_execute code environment Reference state effects⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
