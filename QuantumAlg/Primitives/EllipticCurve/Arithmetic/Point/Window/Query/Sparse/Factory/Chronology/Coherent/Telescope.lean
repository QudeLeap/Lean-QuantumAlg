/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Natural
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence.Blocks

/-! # Telescoping mathematical preparation on the original chronological record spine -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open Kronecker

noncomputable section

private lemma reference_action_identity {ctx : RuntimeCtx .quantum} {Reference : Register} :
    referenceAction (ctx := ctx) (1 : UnitaryOperator Reference) = 1 := by
  apply Subtype.ext
  exact Matrix.one_kronecker_one

private lemma reference_identity_state {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Record : Type} [Fintype Record] (state : State ctx Reference Record)
    (operator : UnitaryOperator Reference) (identity : operator = 1) :
    state.applyUnitary (fun _ => referenceAction (ctx := ctx) operator) = state := by
  have action := (congrArg (referenceAction (ctx := ctx)) identity).trans reference_action_identity
  apply ExecutionState.ext
  intro record
  change DensityOperator.applyUnitary _ (state.block record) = state.block record
  rw [action, DensityOperator.applyUnitary_one]

variable {totalBits : Nat} {ctx : RuntimeCtx .quantum}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  (window : WindowIndex totalBits →
    Circuit (.quantum AlgorithmGate.model .empty operations services) ctx ctx true)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment)
  (Reference : Register) (fed : WindowStepState window Reference)

private def fedWindowSequence :
    (indices : List (WindowIndex totalBits)) → (History : Type) → [Fintype History] →
      State ctx Reference (services.HiddenState × History) →
        State ctx Reference
          (services.HiddenState × (History × (sequenceCode window indices).Path))
  | [], _, _, source => ((sequenceCode window []).execute environment Reference source)
  | index :: rest, History, _, source =>
      State.associateSequenceHistory
        (fedWindowSequence rest (History × (window index).Path) (fed index History source))

private lemma fed_window_sequence_nil
    (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    fedWindowSequence window environment Reference fed [] History state =
      (sequenceCode window []).execute environment Reference state := rfl

private lemma fed_window_sequence_nil_of_eq
    (History : Type) [Fintype History]
    (changed state : State ctx Reference (services.HiddenState × History))
    (same : changed = state) :
    fedWindowSequence window environment Reference fed [] History changed =
      (sequenceCode window []).execute environment Reference state := by
  subst changed
  exact fed_window_sequence_nil window environment Reference fed History state

private lemma fed_window_sequence_cons (index : WindowIndex totalBits)
    (rest : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    fedWindowSequence window environment Reference fed (index :: rest) History state =
      State.associateSequenceHistory
        (fedWindowSequence window environment Reference fed rest
          (History × (window index).Path) (fed index History state)) := rfl

attribute [local irreducible] fedWindowSequence

private def executedWindowStep : WindowStepState window Reference := by
  intro index History _ state
  exact (window index).execute environment Reference state

private abbrev WindowSequenceOutput (indices : List (WindowIndex totalBits)) (History : Type)
    [Fintype History] :=
  State ctx Reference (services.HiddenState × (History × (sequenceCode window indices).Path))

private def executeWindowSequence (indices : List (WindowIndex totalBits))
    (History : Type) [Fintype History] (state : State ctx Reference (services.HiddenState ×
      History)) :
    WindowSequenceOutput window Reference indices History :=
  (sequenceCode window indices).execute environment Reference state

private def FedSequenceAgrees (indices : List (WindowIndex totalBits)) (History : Type)
    [Fintype History] (fedInput actualInput : State ctx Reference (services.HiddenState ×
      History)) :
    Prop :=
  @Eq (WindowSequenceOutput window Reference indices History)
    (fedWindowSequence window environment Reference fed indices History fedInput)
    (executeWindowSequence window environment Reference indices History actualInput)

private lemma fed_sequence_cons_agrees (index : WindowIndex totalBits)
    (rest : List (WindowIndex totalBits)) (History : Type) [Fintype History]
    (fedInput actualInput : State ctx Reference (services.HiddenState × History))
    (tail : FedSequenceAgrees window environment Reference fed rest (History × (window index).Path)
      (fed index History fedInput)
      (executedWindowStep window environment Reference index History actualInput)) :
    FedSequenceAgrees window environment Reference fed (index :: rest) History fedInput
      actualInput := by
  unfold FedSequenceAgrees executeWindowSequence at tail ⊢
  have next := congrArg (State.associateSequenceHistory (First := (window index).Path)
    (Second := (sequenceCode window rest).Path) (History := History)) tail
  have start := fed_window_sequence_cons window environment Reference fed index rest History
    fedInput
  have actual := Circuit.execute_seq_associateSequenceHistory (window index)
    (sequenceCode window rest) environment Reference actualInput
  exact start.trans (next.trans actual.symm)

private lemma fed_sequence_agrees_congr_left (indices : List (WindowIndex totalBits))
    (History : Type) [Fintype History]
    (left right actual : State ctx Reference (services.HiddenState × History))
    (same : left = right)
    (agrees : FedSequenceAgrees window environment Reference fed indices History right actual) :
    FedSequenceAgrees window environment Reference fed indices History left actual := by
  cases same
  exact agrees

private lemma fed_sequence_preparation
    (prepare : List (WindowIndex totalBits) → (History : Type) → [Fintype History] →
      State ctx Reference (services.HiddenState × History) →
        State ctx Reference (services.HiddenState × History))
    (terminal : ∀ (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      FedSequenceAgrees window environment Reference fed [] History (prepare [] History state)
        state)
    (ordered : List (WindowIndex totalBits) → Prop)
    (tailOrdered : ∀ index rest, ordered (index :: rest) → ordered rest)
    (domain : WindowInputDomain totalBits ctx services Reference)
    (head : ∀ index rest (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      ordered (index :: rest) → domain index History state →
        fed index History (prepare (index :: rest) History state) =
          prepare rest (History × (window index).Path)
            (executedWindowStep window environment Reference index History state))
    (indices : List (WindowIndex totalBits)) :
    ∀ (History : Type) [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      ordered indices →
      windowSequenceDomain window Reference (executedWindowStep window environment Reference)
        domain indices History state →
      FedSequenceAgrees window environment Reference fed indices History
        (prepare indices History state) state := by
  induction indices with
  | nil =>
      intro History _ state _ _
      exact terminal History state
  | cons index rest ih =>
      intro History _ state order supported
      let prepared := prepare (index :: rest) History state
      let current := executedWindowStep window environment Reference index History state
      let fedCurrent := fed index History prepared
      rcases supported with ⟨headSupported, tailSupported⟩
      have feed := head index rest History state order headSupported
      have later := ih _ current (tailOrdered index rest order) tailSupported
      have tail := fed_sequence_agrees_congr_left window environment Reference fed rest
        _ fedCurrent _ current feed later
      exact fed_sequence_cons_agrees window environment Reference fed index rest History
        prepared state tail

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
