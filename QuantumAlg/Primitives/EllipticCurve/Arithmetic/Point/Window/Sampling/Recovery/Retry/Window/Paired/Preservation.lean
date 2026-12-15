/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.ReadProtection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Offset.Work.CarriedOffset
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Paid.PointRead
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Retry.Protected.ReadFrame

/-! # Measured retry windows preserve the loaded offset and every paid operand -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window.Source
open ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma keep_scheduled_amount {ctx : RuntimeCtx .quantum} {total active : Nat}
    {ports : Ports ctx total active} (bits : Bits active)
    (before paid returned : Store ctx) (shape : CShape) (read : CInputRef ctx shape)
    (same : returned = outcomeStore active ports paid bits)
    (stable : paid.read read = before.read read)
    (free : ∀ slot, (ports.results slot).key ∉ read.storageKeys) :
    returned.read read = before.read read := by
  subst returned
  exact (@outcome_store_preserves_input ctx total active ports paid bits shape read
    (ports_output_keys_avoid ports read.storageKeys free)).trans stable

attribute [local irreducible] raw_fed_bank_partition_blocks

private def raw_stable_read {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃
      (Qubits (Nat.add before (Nat.add (seedActiveWidth high low) later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (R : Register) {H : Type} [finite : Fintype H]
    (state : State outer (S.prod R) (Prod services.HiddenState H))
    (ready : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (last : Circuit (Call.Control.model services) outer outer true)
    (same : (rawFedSourceHead bank ports scratch coordinates services environment R).code = last)
    (entry : ScheduledPathPaidReadEntry outer services H)
    (mask : ScheduledPathPaidReadMask bank services) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let table := terminalTableFrame outer capacity high low
  let trace := @raw_fed_path_paid_store_readback params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment spec R H finite state ready
    last same
  let stable := @original_bank_keeps_read params capacity rows high low total outer bank ports
    scratch S _ digits services environment spec R H finite state ready
  let scheduled := trace.scheduled_emitted entry mask
  let applyRead := @keep_scheduled_amount outer total (seedActiveWidth high low) ports mask.2
    entry.1 (trace.paid entry mask) _
  fun {shape : CShape} (read : CInputRef outer shape) resetFree workFree =>
    let columnFree := feedback_scope_ports_free bank (table.2.transport.liftInput read)
    let kept := (@stable shape read resetFree workFree columnFree entry mask.1).down
    PLift.up (applyRead shape read scheduled kept)

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (R : Register) (witness : Input.Witness w s)
  (spec : ModulusSpec w)
  (index : WindowIndex (Nat.add s 4)) {H : Type} [finite : Fintype H]
  (state : ActualPairedRetryState base w s empty services R H)
  (ready : retryWindowInputDomain base w s empty params within odd nontrivial services R
    index H state)
  (entry : Store (RetryContext base w s empty) × (Prod services.HiddenState H))
  (mask : RetryMeasuredMask base w s empty params within odd nontrivial services index)

private def retry_stable_input :=
  let total := Nat.add s 4
  let outer := RetryContext base w s empty
  let position := positionForWindowIndex index
  let bank := retry_affine_bank base w s empty params within odd nontrivial position
  let ports := retry_affine_ports base w s empty params within odd nontrivial position
  let scratch := retryResetResult base w s empty
  let digits := @chronologicalCutCoordinates total w position
  let code := retryPairedWindowCode base w s empty params within odd nontrivial services index
  let same := retry_window_source_code_at base w s empty params within odd nontrivial
    services environment R index
  @raw_stable_read params w _ _ _ total (windowSourceStart position) (windowSourceLater position)
    outer bank ports scratch (PairedWindowSource total) digits services environment spec R H finite
    state ready code same

-- Transport each operand domain along its own read equality without expanding the full store.
private def lift_paid_row {A : Type} (valid : A → Prop) {before after : A}
    (kept : PLift (after = before)) : PLift (valid before → valid after) :=
  PLift.up (fun ok => kept.down.symm ▸ ok)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
