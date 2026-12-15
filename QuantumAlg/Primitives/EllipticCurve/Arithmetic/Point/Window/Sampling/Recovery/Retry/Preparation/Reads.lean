/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Semantics
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Reset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Sequence

/-! # The actual draw, reset and paid reload preserve every unrelated borrowed read -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Query.Sparse.Source Query.Sparse.Source.PreparedReset

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

variable {ctx : RuntimeCtx .quantum} {w scalarWidth : Nat}
  {services : ClassicalOracleModel} (env : (StoredWordInput.model services).Environment)
  {shape : CShape} (read : CInputRef ctx shape) (property : shape.Value → Prop)

private lemma draw_preserves_borrowed
    (witness : Input.Witness w scalarWidth)
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (free : raw.key ∉ read.storageKeys)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (initialized : ReadSupport state input (Input.valid witness))
    (supported : ReadSupport state read property) :
    ReadSupport ((OffsetPoint.Runtime.into (model := StoredWordInput.model services)
      input raw).execute env Reference state) read property := by
  obtain ⟨step, actual, written⟩ := OffsetPoint.Runtime.into_sampleRecord
    (model := StoredWordInput.model services) (environment := env) witness input raw
  rw [actual Reference state]
  intro result positive
  obtain ⟨⟨before, draw⟩, field, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ result).mp positive
  have earlier := kernelChoice_source_mass_pos state
    (fun _ => BitWord.Random.uniformBits scalarWidth) before draw live
  have newlyWritten := written (before.1, before.2.1) draw (initialized before earlier)
  have same : (step (before.1, before.2.1) draw).1.1 = result.1 := congrArg Prod.fst field
  rw [← same, newlyWritten, Store.read_write_of_not_mem_storageKeys _ _ _ _ free]
  exact supported before earlier

private lemma reset_preserves_borrowed {width : Nat}
    (physical : QubitLayout width) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (scratch : CWriteRef ctx (.finite 2)) (free : scratch.key ∉ read.storageKeys) :
    CircuitReadSupport env read property (fullBankReset physical same scratch services) := by
  intro Reference History _ state supported
  simp only [fullBankReset, Circuit.execute_identity_embed]
  exact reset_range_preserves_reads read property services env ctx.systemCount id
    (fun bit => QubitReadouts.outputAt _ (fullReset_qubit physical same bit) scratch)
    (fun bit => QuditShift.qubitRealizations _ _ (fullReset_qubit physical same bit) .empty)
    (fun bit => by rw [QubitReadouts.outputAt_key]; exact free) state supported

private lemma load_preserves_borrowed
    (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
    (positions : Fin (w + w) ↪ Fin bank.count)
    (placement : ∀ index,
      physical.toQuantum.wire ((Initialization.word w).bit index).wire =
        bank.layout.wire (positions index))
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (x y : CInputRef ctx (.unsignedWord w)) :
    CircuitReadSupport env read property
      (Initialization.Stored.code bank physical positions placement x y services) := by
  obtain ⟨path, actual⟩ := Initialization.Stored.code_execute bank physical positions placement
    same x y services env
  intro Reference History _ state supported
  rw [actual Reference state]
  exact map_preserves_read_support read property _ _ (fun _ => rfl)
    (applyUnitary_read_support state _ read property supported)

private lemma keeps_after_paid_prefix
    (draw next : Circuit (StoredWordInput.model services) ctx ctx)
    (keep : CircuitReadSupport env read property next)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (preserved : ReadSupport (draw.execute env Reference state) read property) :
    ReadSupport ((draw.seq next).execute env Reference state) read property := by
  rw [Circuit.execute_seq]
  exact mapHistory_read_support _ _ read property
    (keep Reference (History × draw.Path) _ preserved)

private lemma restart_keeps_borrowed
    (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
    (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (positions : Fin (w + w) ↪ Fin bank.count)
    (placement : ∀ index,
      physical.toQuantum.wire ((Initialization.word w).bit index).wire =
        bank.layout.wire (positions index))
    (witness : Input.Witness w scalarWidth) (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))
    (rawFree : raw.key ∉ read.storageKeys) (scratchFree : scratch.key ∉ read.storageKeys)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (initialized : ReadSupport state input (Input.valid witness))
    (supported : ReadSupport state read property) :
    ReadSupport ((restartSameBank bank physical same positions placement input raw scratch
      services).execute env Reference state) read property := by
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same scratch services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  have saved := draw_preserves_borrowed env read property witness input raw rawFree
    Reference state initialized supported
  let suffix := circuit_seq_read_support env read property reset load
    (reset_preserves_borrowed env read property physical same scratch scratchFree)
    (load_preserves_borrowed env read property bank physical positions placement same
      (restartX raw) (restartY raw))
  exact keeps_after_paid_prefix env read property draw (reset.seq load) suffix
    Reference state saved

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
