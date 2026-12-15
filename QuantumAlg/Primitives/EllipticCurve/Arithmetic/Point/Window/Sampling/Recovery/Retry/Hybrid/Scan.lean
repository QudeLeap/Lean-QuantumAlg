/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Soundness.Verifier
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Core.Execution.Circuit.Support.Sequence
import all QuantumAlg.Core.Execution.Preparation.Source
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Core.Execution.Store.Read

/-! # The bounded solution reaches the common output through the actual retained cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

open PreparedReset

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

attribute [local irreducible] Circuit.execute

section Transport

variable {first middle final : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {shape : CShape} {environment : (StoredWordInput.model services).Environment}

/-- The destination read has the source property on every live block, for every history. -/
private def carriesRead
    (environment : (StoredWordInput.model services).Environment)
    (code : Circuit (StoredWordInput.model services) first final)
    (input : CInputRef first shape) (output : CInputRef final shape) : Prop :=
  ∀ {R : Register} {H : Type} [Fintype H] (state : State first R (services.HiddenState × H))
    (claim : shape.Value → Prop), ReadSupport state input claim →
      ReadSupport (code.execute environment R state) output claim

private lemma carriesRead.seq
    {left : Circuit (StoredWordInput.model services) first middle}
    {right : Circuit (StoredWordInput.model services) middle final}
    {input : CInputRef first shape} {saved : CInputRef middle shape}
    {output : CInputRef final shape}
    (before : carriesRead environment left input saved)
    (after : carriesRead environment right saved output) :
    carriesRead environment (left.seq right) input output := by
  intro R H _ state claim supported
  exact Circuit.supported_store_seq environment left right R state
    (fun store => claim (store.read output))
    (after _ claim (before state claim supported))

/-- A supported extension remembers the source of its read. -/
private lemma supported_projection {A B : Type} [Fintype A] [Fintype B] {R : Register}
    (state : ExecutionState A R) (step : A → B) (decision : DecidableEq B)
    {after : ExecutionState B R}
    (effect : after = @ExecutionState.mapClassical _ _ _ _ _ decision state step)
    (returned : B) (positive : 0 < (after.block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧ step original = returned := by
  rw [effect] at positive
  obtain ⟨original, same, live⟩ :=
    (@ExecutionState.mapClassical_block_mass_pos_iff _ _ _ _ decision _
      state step returned).mp positive
  exact ⟨original, live, same⟩

private lemma carry_retain (result : CShape) (input : CInputRef first shape) :
    carriesRead environment
      (Circuit.retain (model := StoredWordInput.model services) first first.canonicalFreshKey
        result first.canonicalFreshKey_fresh) input
      (input.underRetained first.canonicalFreshKey result first.canonicalFreshKey_fresh) := by
  intro R H _ state claim supported returned live
  have effect := Circuit.execute_retain (model := StoredWordInput.model services)
    environment state first.canonicalFreshKey result first.canonicalFreshKey_fresh
  obtain ⟨original, positive, same⟩ := supported_projection _ _ _ effect returned live
  have kept := congrArg Prod.fst same
  dsimp only at kept
  rw [← kept, Store.read_pushRetained_underRetained]
  exact supported original positive

private lemma carry_transfer {width : Nat}
    (input : CInputRef first (.option (.unsignedWord width)))
    (output : CWriteRef first (.option (.unsignedWord width))) :
    carriesRead environment (SmallOrder.Output.transfer input output)
      input (.storage output.toCStorageRef) := by
  intro R H _ state claim supported
  obtain ⟨step, actual, store⟩ :=
    SmallOrder.Output.transfer_record (model := StoredWordInput.model services)
      input output environment
  rw [actual R state]
  apply records_certify_read
  intro original positive
  dsimp only
  rw [store, Store.read_write_same]
  exact supported original positive

end Transport

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  {services : ClassicalOracleModel} (environment : (StoredWordInput.model services).Environment)

private lemma carry_scan_bank {shape : CShape}
    (input : CInputRef (scanContext base capacity scalarWidth) shape) :
    let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
    let lifted := (Factory.Prepared.transport base capacity scalarWidth rows empty).liftInput input
    carriesRead environment (scanBank base capacity scalarWidth empty services) input lifted := by
  intro rows lifted R H _ state claim supported entry live
  let ctx := scanContext base capacity scalarWidth
  let key := Factory.Prepared.bankKey base capacity scalarWidth rows
  let layout := (Factory.Prepared.layout capacity).toQuantum
  let disjoint := Factory.Prepared.bank_disjoint base capacity scalarWidth rows empty
  obtain ⟨original, positive, same⟩ := Circuit.prepareZero_supported_source key layout
    ctx.canonicalFreshKey_fresh disjoint environment R state entry live
  rw [← same]
  dsimp only [lifted]
  rw [Factory.Prepared.transport_input, Store.read_pushOwnedLayout_underOwnedLayout]
  exact supported original positive


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
