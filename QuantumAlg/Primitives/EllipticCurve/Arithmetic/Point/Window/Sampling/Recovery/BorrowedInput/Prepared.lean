/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Record
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Semantics
import all QuantumAlg.Core.Execution.Random.Kernel
import all QuantumAlg.Core.Execution.State.Support

/-! # The actual paid source and loaded bank preserve the original complete verifier input -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset QuantumFourierTransform.Semiclassical.Window

attribute [local instance] Classical.decEq

/-- The sampled step retains the original read on the same returned Store. -/
private lemma sampled_read_valid_at_return {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden Sample Path : Type} {shape : CShape}
    (step : Store pre × Hidden → Sample → (Store post × Hidden) × Path)
    (observed : CInputRef pre shape) (lifted : CInputRef post shape)
    (valid : shape.Value → Prop)
    (preserved : ∀ (before : Store pre × Hidden) (value : Sample), valid (before.1.read observed) →
      (step before value).1.1.read lifted = before.1.read observed)
    (before : Store pre × Hidden) (value : Sample) (returned : Store post)
    (inputValid : valid (before.1.read observed))
    (sameStore : (step before value).1.1 = returned) : valid (returned.read lifted) := by
  cases sameStore
  have sameRead := preserved before value inputValid
  exact (congrArg valid sameRead).mpr inputValid

private def sampledStoreUpdate {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden History Sample Path : Type}
    (step : Store pre × Hidden → Sample → (Store post × Hidden) × Path)
    (entry : (Store pre × (Hidden × History)) × Sample) :
    Store post × (Hidden × (History × Path)) :=
  let result := step (entry.1.1, entry.1.2.1) entry.2
  (result.1.1, (result.1.2, (entry.1.2.2, result.2)))

private lemma sampled_register_mass {C : Type} [Fintype C] {R S Reference : Register}
    (same : R = S) (state : ExecutionState C (R.prod Reference)) (record : C) :
    ((Eq.mp (congrArg (fun register => ExecutionState C (register.prod Reference)) same)
      state).block record).mass = (state.block record).mass := by
  cases same
  rfl

private lemma sample_update_preserves_read {kind : ProblemKind} {pre post : RuntimeCtx kind}
    {Hidden History Sample Path : Type} [Fintype Hidden] [Fintype History]
    [Fintype Sample] [Fintype Path] {Reference : Register} {shape : CShape}
    (state : State pre Reference (Hidden × History))
    (sample : Store pre × (Hidden × History) → PMF Sample)
    (step : Store pre × Hidden → Sample → (Store post × Hidden) × Path)
    (decision : DecidableEq (Store post × (Hidden × (History × Path))))
    (observed : CInputRef pre shape) (lifted : CInputRef post shape)
    (valid : shape.Value → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass → valid (entry.1.read observed))
    (preserved : ∀ (before : Store pre × Hidden) (value : Sample), valid (before.1.read observed) →
      (step before value).1.1.read lifted = before.1.read observed)
    (returned : Store post × (Hidden × (History × Path)))
    (positive : 0 < ((@ExecutionState.mapClassical _ _ _ _ _ decision
      (kernelChoice state sample) (sampledStoreUpdate step)).block returned).mass) :
    valid (returned.1.read lifted) := by
  obtain ⟨original, recordEq, originalPositive⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _
      (kernelChoice state sample) (sampledStoreUpdate step) returned).mp positive
  have store : (sampledStoreUpdate step original).1 = returned.1 := congrArg Prod.fst recordEq
  have live := kernelChoice_source_mass_pos state sample original.1 original.2 originalPositive
  have inputValid := supported original.1 live
  let before : Store pre × Hidden := (original.1.1, original.1.2.1)
  exact sampled_read_valid_at_return step observed lifted valid preserved before original.2
    returned.1 inputValid store

private lemma large_paid_classical_input_support
    {model : ExecutionModel} [BitWord.Selected model]
    (base : RuntimeCtx model.kind) (capacity scalarWidth count : Nat)
    (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (model.HiddenState × History))
    (valid : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (returned)
    (positive : 0 < (((SmallOrder.Preparation.code (model := model)
      count input).execute environment Reference state).block returned).mass) :
    Input.valid witness (returned.1.read (SmallOrder.Preparation.originalInput count input)) := by
  obtain ⟨step, equation, correct, _distribution⟩ :=
    SmallOrder.Preparation.code_large_sampleRecord (model := model)
      count witness input environment large
  rw [equation Reference state valid, sampled_register_mass
    (same := (SmallOrder.Preparation.post_register base capacity scalarWidth count).symm)]
    at positive
  refine sample_update_preserves_read state (fun _ => BitWord.Random.uniformBits scalarWidth)
    step _
    input (SmallOrder.Preparation.originalInput count input) (Input.valid witness) valid ?_
    returned positive
  intro original sample legal
  rcases correct original sample legal with
    ⟨_const, _rows, _offset, _lower, _upper, _fits, _nonzero, _empty, _flag, read⟩
  exact read input

private lemma paid_prepared_original_input_support
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let count := SmallOrder.Preparation.windowBaseCount scalarWidth
    let prepared := paidPreparedState base capacity scalarWidth empty services input
      environment Reference state
    ReadSupport prepared (Factory.Prepared.originalInput base capacity scalarWidth count empty
      input) (Input.valid witness) := by
  intro count prepared returned positive
  obtain ⟨fromG1, mass, read⟩ := Factory.Prepared.code_supported_read base capacity scalarWidth
    count empty services input environment Reference state returned positive
  have supported := large_paid_classical_input_support (model := StoredWordInput.model services)
    base capacity scalarWidth count witness input environment Reference state valid large
    fromG1 mass
  have carried := read (SmallOrder.Preparation.originalInput count input)
  exact (congrArg (Input.valid witness) carried).mpr supported

private lemma paid_retained_original_input_support
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat) (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
    (input : CInputRef base (Input.shape capacity scalarWidth))
    (environment : (StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (valid : PositiveReadDomain state input (Input.valid witness))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth) :
    let retained := paidRetainedState base capacity scalarWidth empty services input environment
      Reference state
    let preparedRead := Factory.Prepared.originalInput base capacity scalarWidth
      (SmallOrder.Preparation.windowBaseCount scalarWidth) empty input
    ReadSupport retained (MeasurementCells.liftInput 2 preparedRead
      (2 * (scalarWidth + 4) + 1)) (Input.valid witness) := by
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let read := Factory.Prepared.originalInput base capacity scalarWidth count empty input
  let prepared := paidPreparedState base capacity scalarWidth empty services input environment
    Reference state
  let condition := Input.valid witness
  let measurementCount : Nat := Nat.add (Nat.mul 2 (Nat.add scalarWidth 4)) 1
  have before := paid_prepared_original_input_support base capacity scalarWidth empty
    services witness input environment Reference state valid large
  have allocated := allocate_preserves_read_support services environment
    measurementCount read condition prepared before
  exact allocated

end

end Query.Sparse.Source

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
