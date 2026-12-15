/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Input.References
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Validity
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Semantics
import all QuantumAlg.Core.Execution.Random.Kernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source

/-! # Every live record of the actual restart contains a legal fresh offset. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Query.Sparse.Source Query.Sparse.Source.PreparedReset

private lemma sampled_offset_has_raw_domain {w scalarWidth : Nat}
    (witness : Input.Witness w scalarWidth) (order : CShape.Word (scalarWidth + 1))
    (sample : CShape.Value (.bits scalarWidth))
    (actualOrder : order.toNat = witness.instanceData.subgroupOrder) :
    Window.Source.rawOffsetDomain witness
      (CShape.unpackEllipticCurvePoint w (OffsetPoint.Runtime.sampledPoint witness order sample)) :=
  let scalar := OffsetSampler.Native.offsetNat order.toNat
    (BitWord.Random.sampleEquiv scalarWidth sample).val
  let valid := OffsetPoint.Runtime.Preparation.sampledPoint_valid witness order sample actualOrder
  ⟨scalar, valid.2.1, actualOrder ▸ valid.2.2.1, valid.2.2.2.1, valid.1⟩

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma recorded_offset_has_raw_domain {ctx : RuntimeCtx .quantum}
    {w scalarWidth : Nat} (witness : Input.Witness w scalarWidth)
    (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w))
    (prior returned : Store ctx) (sample : CShape.Value (.bits scalarWidth))
    (initialized : Input.valid witness (prior.read input))
    (same : returned = prior.write raw (CShape.unpackEllipticCurvePoint w
      (OffsetPoint.Runtime.sampledPoint witness (prior.read (Input.orderRef input)) sample))) :
    Window.Source.rawOffsetDomain witness (returned.read (.storage raw.toCStorageRef)) := by
  have exactOrder : (prior.read (Input.orderRef input)).toNat =
      witness.instanceData.subgroupOrder := by
    rw [Input.read_orderRef]
    exact Input.valid_order witness initialized
  rw [same, Store.read_write_same]
  exact sampled_offset_has_raw_domain witness (prior.read (Input.orderRef input)) sample exactOrder

private lemma paid_draw_offset_support {ctx : RuntimeCtx .quantum}
    {w scalarWidth : Nat} {services : ClassicalOracleModel}
    (environment : (StoredWordInput.model services).Environment)
    (witness : Input.Witness w scalarWidth) (input : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (valid : ReadSupport state input (Input.valid witness)) :
    let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
    ReadSupport (draw.execute environment Reference state) (.storage raw.toCStorageRef)
      (Window.Source.rawOffsetDomain witness) := by
  classical
  dsimp only
  obtain ⟨step, actual, written⟩ := OffsetPoint.Runtime.into_sampleRecord
    (model := StoredWordInput.model services) (environment := environment) witness input raw
  rw [actual Reference state]
  intro result positive
  obtain ⟨⟨before, draw⟩, field, live⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ result).mp positive
  have earlier := kernelChoice_source_mass_pos state
    (fun _ => BitWord.Random.uniformBits scalarWidth) before draw live
  have initialized := valid before earlier
  have same : (step (before.1, before.2.1) draw).1.1 = result.1 := congrArg Prod.fst field
  exact recorded_offset_has_raw_domain witness input raw before.1 result.1 draw initialized
    (same.symm.trans (written (before.1, before.2.1) draw initialized))

private lemma retry_reset_key_avoids_raw {ctx : RuntimeCtx .quantum} {w : Nat}
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2)) :
    scratch.key ∉ (CInputRef.storage raw.toCStorageRef).storageKeys := by
  change ¬List.Mem scratch.key [raw.key]
  intro member
  have equal := CStorageRef.storageRef_shape_eq_of_key
    scratch.toCStorageRef raw.toCStorageRef (List.mem_singleton.mp member)
  cases equal

variable {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {R : Register} {H : Type} [Fintype H] {w scalarWidth : Nat}
  (environment : (StoredWordInput.model services).Environment)
  (bank : OwnedBank ctx) (physical : QubitLayout (encoding w).width)
  (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (positions : Fin (w + w) ↪ Fin bank.count)
  (placement : ∀ index,
    physical.toQuantum.wire ((Initialization.word w).bit index).wire =
      bank.layout.wire (positions index))
  (input : CInputRef ctx (Input.shape w scalarWidth))
  (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))
  (witness : Input.Witness w scalarWidth)
  (state : State ctx R (services.HiddenState × H))

private lemma restart_offset_is_legal (valid : ReadSupport state input (Input.valid witness)) :
    let restart := restartSameBank bank physical same positions placement input raw scratch services
    ReadSupport (restart.execute environment R state) (.storage raw.toCStorageRef)
      (Window.Source.rawOffsetDomain witness) := by
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) input raw
  let reset := fullBankReset physical same scratch services
  let load := Initialization.Stored.code bank physical positions placement
    (restartX raw) (restartY raw) services
  let read := CInputRef.storage raw.toCStorageRef
  let property := Window.Source.rawOffsetDomain witness
  let kept := circuit_seq_read_support environment read property reset load
    (reset_preserves_borrowed environment read property physical same scratch
      (retry_reset_key_avoids_raw raw scratch))
    (load_preserves_borrowed environment read property bank physical positions placement same
      (restartX raw) (restartY raw))
  exact keeps_after_paid_prefix environment read property draw (reset.seq load) kept
    R state (paid_draw_offset_support environment witness input raw R state valid)

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
