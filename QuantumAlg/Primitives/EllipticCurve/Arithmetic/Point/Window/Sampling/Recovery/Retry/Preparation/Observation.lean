/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Draw
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.StoreEvent
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Reads

/-! # The freshly sampled point distribution survives the actual reset and reload -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open Query.Sparse.Source Query.Sparse.Source.PreparedReset

local instance {Alpha : Type} : DecidableEq Alpha := Classical.decEq Alpha

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  {R : Register} {H : Type} [Fintype H]

private lemma kept_read_event {shape : CShape} (read : CInputRef ctx shape)
    (test : shape.Value → Bool) (wanted : Bool)
    (code : Circuit (StoredWordInput.model services) ctx ctx)
    (state : State ctx R (services.HiddenState × H))
    (transport : ∀ flag,
      CircuitReadSupport environment read (fun value => test value = flag) code) :
    (code.execute environment R state).effectWeight
      (fun entry => if test (entry.1.read read) = wanted then Effect.one _ else Effect.zero _) =
    state.effectWeight
      (fun entry => if test (entry.1.read read) = wanted then Effect.one _ else Effect.zero _) := by
  let observe (store : Store ctx) := test (store.read read)
  apply actual_flag_mass code environment state observe observe wanted
  intro flag
  exact transport flag R H _ (fun entry positive =>
    selected_supported state (fun entry => observe entry.1) flag entry positive)

private lemma restart_reset_raw_free {w : Nat}
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2)) :
    scratch.key ∉ (CInputRef.storage raw.toCStorageRef).storageKeys := by
  change ¬List.Mem scratch.key [raw.key]
  intro member
  have equal := CStorageRef.storageRef_shape_eq_of_key
    scratch.toCStorageRef raw.toCStorageRef (List.mem_singleton.mp member)
  cases equal

private lemma mapped_bool_true_mass {Label : Type} [Fintype Label] {Register : QuantumAlg.Register}
    (state : ExecutionState Label Register) (observe : Label → Bool) :
    ((state.mapClassical observe).block true).mass =
      state.effectWeight (fun entry => if observe entry = true then Effect.one _
        else Effect.zero _) := by
  rw [← selected_mass]
  rw [ExecutionState.mapClassical_block_mass, ExecutionState.selectClassical_mass]

private lemma keep_event_after_prefix {shape : CShape} (read : CInputRef ctx shape)
    (test : shape.Value → Bool)
    (draw resetAndLoad : Circuit (StoredWordInput.model services) ctx ctx)
    (state : State ctx R (services.HiddenState × H))
    (kept : ∀ flag,
      CircuitReadSupport environment read (fun value => test value = flag) resetAndLoad) :
    ((draw.seq resetAndLoad).execute environment R state).effectWeight
      (fun entry => if test (entry.1.read read) = true then Effect.one _ else Effect.zero _) =
    (((draw.execute environment R state).mapClassical
      (fun entry => test (entry.1.read read))).block true).mass := by
  let effects (store : Store ctx) :=
    if test (store.read read) = true then Effect.one (ctx.register.prod R) else Effect.zero _
  exact (storedWeight_seq draw resetAndLoad state effects).trans
    ((kept_read_event environment read test true resetAndLoad
      (draw.execute environment R state) kept).trans (mapped_bool_true_mass _ _).symm)

variable {w scalarWidth : Nat}
  (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (w + w) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))

private lemma resetLoad_keeps_raw_field
    (test : CShape.Value (PointEquality.RawPointShape w) → Bool) (flag : Bool) :
    let read := CInputRef.storage raw.toCStorageRef
    let reset := fullBankReset physical same scratch services
    let load := Initialization.Stored.code bank physical positions placement
      (restartX raw) (restartY raw) services
    CircuitReadSupport environment read (fun value => test value = flag) (reset.seq load) := by
  let read := CInputRef.storage raw.toCStorageRef
  let property := fun value => test value = flag
  let reset := fullBankReset physical same scratch services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  have resetSafe := reset_preserves_borrowed environment read property physical same scratch
    (restart_reset_raw_free raw scratch)
  have loadSafe := load_preserves_borrowed environment read property bank physical positions
    placement same (restartX raw) (restartY raw)
  exact circuit_seq_read_support environment read property reset load resetSafe loadSafe

private def circuitStoredEventMass
    (code : Circuit (StoredWordInput.model services) ctx ctx)
    (environment : (StoredWordInput.model services).Environment)
    (state : State ctx R (services.HiddenState × H)) (observe : Store ctx → Bool) : ℝ :=
  (code.execute environment R state).effectWeight
    (fun entry => if observe entry.1 = true then Effect.one _ else Effect.zero _)

/-- The actual completed restart has the same offset law on every positive input fiber. -/
private lemma restartSameBank_offset_event
    (witness : Input.Witness w scalarWidth)
    (state : State ctx R (services.HiddenState × H))
    (valid : ReadSupport state input (Input.valid witness))
    (test : CShape.Value (PointEquality.RawPointShape w) → Bool) :
    circuitStoredEventMass (restartSameBank bank physical same positions placement input raw
      scratch services) environment state
      (fun store => test (store.read (.storage raw.toCStorageRef))) =
    state.mass * (SmallOrder.Preparation.offsetEventLaw w scalarWidth witness test true).toReal
    := by
  let observed := CInputRef.storage raw.toCStorageRef
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same scratch services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  have keeps := resetLoad_keeps_raw_field environment bank physical same positions placement
    raw scratch test
  have transferred := keep_event_after_prefix environment observed test draw (reset.seq load)
    state keeps
  have fresh := restart_draw_event_mass witness input raw environment state valid test
  exact transferred.trans fresh

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
