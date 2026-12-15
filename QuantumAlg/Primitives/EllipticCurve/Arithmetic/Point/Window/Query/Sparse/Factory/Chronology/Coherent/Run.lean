/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Telescope
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Index

/-! # The complete actual sparse schedule consumes the single original paired preparation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window.Source Kronecker

noncomputable section

private lemma position_of_chronological_index {totalBits : Nat}
    (position : Fin (completedWindowCount totalBits)) :
    positionForWindowIndex (chronologicalIndex totalBits position) = position := by
  refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
    (fun index => ?_) (fun index => ?_) position
  · simp only [chronologicalIndex_first, positionForWindowIndex, Fin.val_zero, ite_true,
      Fin.rev_rev]
  · simp only [chronologicalIndex_second, positionForWindowIndex, Fin.val_one, Nat.one_ne_zero,
      ite_false, Fin.rev_rev]

private lemma prepared_schedule_cut_positions {total : Nat} (index : WindowIndex total)
    (rest : List (WindowIndex total)) (order : ScheduledSuffix (index :: rest)) :
    (positionForWindowIndex index).val = consumedWindows (index :: rest) ∧
      (positionForWindowIndex index).val + 1 = consumedWindows rest := by
  let cut : Fin (completedWindowCount total) :=
    ⟨consumedWindows (index :: rest), scheduled_suffix_position index rest order⟩
  obtain ⟨indexAt, consumed, _⟩ := scheduled_suffix_cons index rest order
  have picked : positionForWindowIndex index = cut :=
    (congrArg positionForWindowIndex indexAt).trans (position_of_chronological_index cut)
  exact ⟨congrArg Fin.val picked,
    (congrArg (fun given : Fin (completedWindowCount total) => given.val + 1)
      picked).trans consumed.symm⟩

private lemma prepared_execute_code_cast {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} (environment : model.Environment) (Reference : Register)
    {first second : Circuit model ctx ctx true} (same : first = second)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History))
    (operator : UnitaryOperator (ctx.register.prod Reference)) :
    cast (congrArg
      (fun code => State ctx Reference (model.HiddenState × (History × code.Path)))
      same) ((first.execute environment Reference state).applyUnitary (fun _ => operator)) =
      (second.execute environment Reference state).applyUnitary (fun _ => operator) := by
  cases same
  rfl

variable
  (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register)

private abbrev pairedWindowCode :=
  chronologicalWindowCode base capacity scalarWidth empty params within odd nontrivial services

private abbrev PairedWindowOutput (History : Type) [Fintype History]
    (code : Circuit (Call.Control.model services)
      (chronologicalRetainedContext base capacity scalarWidth empty)
      (chronologicalRetainedContext base capacity scalarWidth empty) true) :=
  RetainedPairedState base capacity scalarWidth empty services Reference
    (History × code.Path)

private lemma paired_window_code_at (index : WindowIndex (scalarWidth + 4)) :
    pairedHeadCode base capacity scalarWidth empty params within odd nontrivial services
      (positionForWindowIndex index) =
    pairedWindowCode base capacity scalarWidth empty params within odd nontrivial services index :=
  (paired_head_code_eq base capacity scalarWidth empty params within odd nontrivial services
    (positionForWindowIndex index)).trans (congrArg
      (pairedWindowCode base capacity scalarWidth empty params within odd nontrivial services)
      (chronologicalIndex_positionForWindowIndex index))

private def pairedFedWindow :
    WindowStepState (pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services) (PairedExecutionReference scalarWidth Reference) := by
  intro index History _ state
  let position := positionForWindowIndex index
  have same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  exact cast (congrArg (PairedWindowOutput base capacity scalarWidth empty services Reference
    History) same) (pairedFedAt base capacity scalarWidth empty params within odd nontrivial
      services environment Reference state position)

private def preparePairedWindows (remaining : List (WindowIndex (scalarWidth + 4)))
    (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History) :=
  state.applyUnitary (fun _ => referenceAction
    (chronologicalSourceAction (scalarWidth + 4) (consumedWindows remaining) Reference))

private lemma paired_fed_window_source_step (index : WindowIndex (scalarWidth + 4))
    (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (zero : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    let code := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services
    let position := positionForWindowIndex index
    let before := chronologicalSourceAction (scalarWidth + 4) position.val Reference
    let after := chronologicalSourceAction (scalarWidth + 4) (position.val + 1) Reference
    pairedFedWindow base capacity scalarWidth empty params within odd nontrivial services
        environment Reference index History (state.applyUnitary (fun _ => referenceAction before)) =
      ((code index).execute environment (PairedExecutionReference scalarWidth Reference)
        state).applyUnitary (fun _ => referenceAction after) := by
  intro code position before after
  have same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  have head := paired_fed_at_head base capacity scalarWidth empty params within odd nontrivial
    services environment Reference state position zero
  let lift := cast (congrArg (PairedWindowOutput base capacity scalarWidth empty services Reference
    History) same)
  exact (congrArg lift head).trans (prepared_execute_code_cast environment
    (PairedExecutionReference scalarWidth Reference) same state (referenceAction after))

private abbrev PairedPrepareStep (index : WindowIndex (scalarWidth + 4))
    (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (before after : Nat) : Prop :=
  let code := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial services
  let source := PairedExecutionReference scalarWidth Reference
  let prepared := prepareRetainedPairedState base capacity scalarWidth empty services Reference
  pairedFedWindow base capacity scalarWidth empty params within odd nontrivial services
      environment Reference index History
      (prepared History state (chronologicalSourceAction (scalarWidth + 4) before Reference)) =
    prepared (History × (code index).Path) ((code index).execute environment source state)
      (chronologicalSourceAction (scalarWidth + 4) after Reference)

private lemma paired_source_scheduled_step (index : WindowIndex (scalarWidth + 4))
    (rest : List (WindowIndex (scalarWidth + 4))) (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (order : ScheduledSuffix (index :: rest))
    (zero : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    PairedPrepareStep base capacity scalarWidth empty params within odd nontrivial services
      environment Reference index History state (consumedWindows (index :: rest))
      (consumedWindows rest) := by
  obtain ⟨before, after⟩ := prepared_schedule_cut_positions index rest order
  let agreed := PairedPrepareStep base capacity scalarWidth empty params within odd nontrivial
    services environment Reference index History state
  have native := paired_fed_window_source_step base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index History state zero
  have transport := congrArg₂ agreed before after
  exact transport.mp native

private abbrev pairedZeroDomain :
    WindowInputDomain (scalarWidth + 4) (chronologicalRetainedContext base capacity scalarWidth
      empty) services (PairedExecutionReference scalarWidth Reference) :=
  fun _ History _ => RetainedPairedZero base capacity scalarWidth empty services Reference History

private lemma paired_windows_source_domain (indices : List (WindowIndex (scalarWidth + 4)))
    (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (zero : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    let code := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services
    let source := PairedExecutionReference scalarWidth Reference
    windowSequenceDomain code source (executedWindowStep code environment source)
      (pairedZeroDomain base capacity scalarWidth empty services Reference) indices History state :=
    by
  intro code source
  let domain := pairedZeroDomain base capacity scalarWidth empty services Reference
  exact window_sequence_domain_of_invariant code source (executedWindowStep code environment source)
    domain (fun _ H _ => RetainedPairedZero base capacity scalarWidth empty services Reference H)
    (fun _ _ _ _ _ clear => clear)
    (fun index _ _ _ current clear =>
      actual_paired_window_zero base capacity scalarWidth empty params within odd nontrivial
        services environment Reference current index clear)
    indices History state zero

private lemma prod_tensor_two_identities (Source Reference : Register) :
    UnitaryOperator.prodTensor (1 : UnitaryOperator Source) (1 : UnitaryOperator Reference) =
      1 := by
  apply Subtype.ext
  exact Matrix.one_kronecker_one

private lemma paired_terminal_source_action :
    chronologicalSourceAction (scalarWidth + 4) (consumedWindows
      ([] : List (WindowIndex (scalarWidth + 4)))) Reference = 1 := by
  have terminal := remaining_source_terminal (scalarWidth + 4)
  have tensor := congrArg
    (fun source => UnitaryOperator.prodTensor source (1 : UnitaryOperator Reference)) terminal
  exact tensor.trans (prod_tensor_two_identities (PairedWindowSource (scalarWidth + 4)) Reference)

private lemma actual_paired_prepared_schedule (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (zero : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    let code := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
      services
    let indices := schedule (scalarWidth + 4)
    let fed := pairedFedWindow base capacity scalarWidth empty params within odd nontrivial
      services environment Reference
    let prepare := preparePairedWindows base capacity scalarWidth empty services Reference
    FedSequenceAgrees code environment (PairedExecutionReference scalarWidth Reference)
      fed indices History (prepare indices History state) state := by
  intro code indices fed prepare
  let source := PairedExecutionReference scalarWidth Reference
  let domain := pairedZeroDomain base capacity scalarWidth empty services Reference
  have ready := paired_windows_source_domain base capacity scalarWidth empty params within odd
    nontrivial services environment Reference indices History state zero
  exact fed_sequence_preparation code environment source fed prepare
    (fun H _ current => fed_window_sequence_nil_of_eq code environment source fed H _ current
      (reference_identity_state current _ (paired_terminal_source_action scalarWidth Reference)))
    ScheduledSuffix (fun index rest order => (scheduled_suffix_cons index rest order).2.2) domain
    (paired_source_scheduled_step base capacity scalarWidth empty params within odd nontrivial
      services environment Reference)
    indices History state (initial_scheduled_suffix (scalarWidth + 4)) ready

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
