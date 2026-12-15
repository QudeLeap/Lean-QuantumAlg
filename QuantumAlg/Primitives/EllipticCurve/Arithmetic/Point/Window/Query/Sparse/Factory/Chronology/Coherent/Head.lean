/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Cut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Head.Interface
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Support
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code

/-! # One chronological sparse head at its original paired source cut -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable
  (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]

private abbrev PairedExecutionReference (scalarWidth : Nat) (Reference : Register) :=
  (PairedWindowSource (scalarWidth + 4)).prod Reference

private abbrev RetainedPairedState (History : Type) [Fintype History] :=
  State (chronologicalRetainedContext base capacity scalarWidth empty)
    (PairedExecutionReference scalarWidth Reference) (services.HiddenState × History)

private def prepareRetainedPairedState (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
    (operator : UnitaryOperator (PairedExecutionReference scalarWidth Reference)) :
    RetainedPairedState base capacity scalarWidth empty services Reference History :=
  state.applyUnitary (fun _ => referenceAction
    (ctx := chronologicalRetainedContext base capacity scalarWidth empty) operator)

private abbrev RetainedPairedZero (History : Type) [Fintype History]
    (state : RetainedPairedState base capacity scalarWidth empty services Reference History) :=
  PairedZeroSupport (ctx := chronologicalRetainedContext base capacity scalarWidth empty)
    (totalBits := scalarWidth + 4) (Reference := Reference) (Record := services.HiddenState ×
      History)
    state

variable (state : RetainedPairedState base capacity scalarWidth empty services Reference History)

private def pairedSourceHead (position : Fin (completedWindowCount (scalarWidth + 4))) :
    SourceHead (chronologicalRetainedContext base capacity scalarWidth empty)
      (PairedExecutionReference scalarWidth Reference) services :=
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let scratch := chronologicalScratch base capacity scalarWidth empty
  let coordinates := chronologicalCutCoordinates capacity position
  rawFedSourceHead bank ports scratch coordinates services environment Reference

private def pairedHeadCode (position : Fin (completedWindowCount (scalarWidth + 4))) :
    Circuit (Call.Control.model services)
      (chronologicalRetainedContext base capacity scalarWidth empty)
      (chronologicalRetainedContext base capacity scalarWidth empty) true :=
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd nontrivial
    index
  let scratch := chronologicalScratch base capacity scalarWidth empty
  (actualWindowResetCode ports scratch services).seq
    ((bank.commonCode services).seq (sparseInverseCode ports services))

private lemma paired_head_code_eq (position : Fin (completedWindowCount (scalarWidth + 4))) :
    pairedHeadCode base capacity scalarWidth empty params within odd nontrivial services position =
      chronologicalWindowCode base capacity scalarWidth empty params within odd nontrivial services
        (chronologicalIndex (scalarWidth + 4) position) :=
  (chronological_window_syntax base capacity scalarWidth empty params within odd nontrivial
    (chronologicalIndex (scalarWidth + 4) position) services).symm

private abbrev RetainedHeadOutput (History : Type) [Fintype History]
    (position : Fin (completedWindowCount (scalarWidth + 4))) :=
  RetainedPairedState base capacity scalarWidth empty services Reference
    (History × (pairedHeadCode base capacity scalarWidth empty params within odd nontrivial
      services position).Path)

private def pairedLiteralAt (position : Fin (completedWindowCount (scalarWidth + 4))) :
    RetainedHeadOutput base capacity scalarWidth empty params within odd nontrivial services
      Reference History position :=
  (pairedHeadCode base capacity scalarWidth empty params within odd nontrivial services
    position).execute environment (PairedExecutionReference scalarWidth Reference) state

private def pairedFedAt (position : Fin (completedWindowCount (scalarWidth + 4))) :
    RetainedHeadOutput base capacity scalarWidth empty params within odd nontrivial services
      Reference History position :=
  (pairedSourceHead base capacity scalarWidth empty params within odd nontrivial services
    environment Reference position).fed History state

private lemma chronological_paired_port_wire
    (position : Fin (completedWindowCount (scalarWidth + 4))) :
    let index := chronologicalIndex (scalarWidth + 4) position
    let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
      nontrivial index
    let ports := chronologicalPorts base capacity scalarWidth empty params within odd
      nontrivial index
    ∀ wire, ports.wires wire = commonWindowWire bank wire := by
  intro index bank ports wire
  rfl

private lemma paired_fed_native_head (position : Fin (completedWindowCount (scalarWidth + 4)))
    (zero : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    (pairedSourceHead base capacity scalarWidth empty params within odd nontrivial services
      environment Reference position).Agrees environment state := by
  let index := chronologicalIndex (scalarWidth + 4) position
  let bank := chronologicalRetainedBank base capacity scalarWidth empty params within odd
    nontrivial index
  let ports := chronologicalPorts base capacity scalarWidth empty params within odd
    nontrivial index
  let scratch := chronologicalScratch base capacity scalarWidth empty
  let coordinates := chronologicalCutCoordinates capacity position
  have wires := chronological_paired_port_wire base capacity scalarWidth empty params within
    odd nontrivial position
  have future := paired_source_future_zero capacity position Reference state zero
  exact raw_fed_source_head_agrees bank ports scratch coordinates services environment Reference
    wires state future

private lemma paired_fed_at_head (position : Fin (completedWindowCount (scalarWidth + 4)))
    (zero : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    let before := chronologicalSourceAction (scalarWidth + 4) position.val Reference
    let after := chronologicalSourceAction (scalarWidth + 4) (position.val + 1) Reference
    let actual := pairedLiteralAt base capacity scalarWidth empty params within odd nontrivial
      services environment Reference state position
    pairedFedAt base capacity scalarWidth empty params within odd nontrivial services environment
        Reference
          (prepareRetainedPairedState base capacity scalarWidth empty services Reference History
            state before) position =
      prepareRetainedPairedState base capacity scalarWidth empty services Reference _ actual
        after := by
  intro before after actual
  have acted := paired_fed_native_head base capacity scalarWidth empty params within odd
    nontrivial services environment Reference state position zero
  have earlier := chronological_cut_before capacity position Reference
  have saved := chronological_cut_after capacity position Reference
  let feed (changed : RetainedPairedState base capacity scalarWidth empty services Reference
      History) :=
    pairedFedAt base capacity scalarWidth empty params within odd nontrivial services environment
      Reference changed position
  let prepared (operator : UnitaryOperator (PairedExecutionReference scalarWidth Reference)) :=
    feed (state.applyUnitary (fun _ => referenceAction operator))
  let emitted := prepareRetainedPairedState base capacity scalarWidth empty services Reference _
    actual
  exact (congrArg prepared earlier.symm).trans (acted.trans (congrArg emitted saved))

private lemma actual_paired_window_zero (index : WindowIndex (scalarWidth + 4))
    (clear : RetainedPairedZero base capacity scalarWidth empty services Reference History state) :
    PairedZeroSupport ((chronologicalWindowCode base capacity scalarWidth empty params within odd
      nontrivial services index).execute environment (PairedExecutionReference scalarWidth
        Reference) state) := by
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let allowed (entry : (PairedExecutionReference scalarWidth Reference).Index) :=
    entry.1 = (0, 0)
  exact retained_window_reference_supported bank services environment (scalarWidth + 4)
    index.start (chronological_window_within index capacity)
    (PairedExecutionReference scalarWidth Reference) allowed state clear

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
