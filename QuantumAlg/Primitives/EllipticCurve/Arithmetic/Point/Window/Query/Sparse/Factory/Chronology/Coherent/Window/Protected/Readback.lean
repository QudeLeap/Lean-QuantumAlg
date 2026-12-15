/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.ReadoutTrace

/-! # Writes and prior reads share the same physical bank record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] raw_fed_bank_partition_blocks raw_fed_measured_window_blocks

private def ReadbackResultKeysFree {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (ports : Ports ctx total (seedActiveWidth high low))
    (scratch : CWriteRef ctx (.finite 2)) : Prop :=
  let table := terminalTableFrame ctx capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  ∀ position : BitPosition total,
    let read := CInputRef.storage (ports.results position).toCStorageRef
    let internal := feedback.2.transport.liftInput (table.2.transport.liftInput read)
    scratch.key ∉ read.storageKeys ∧
      (∀ key ∈ bank.frame.workKeys, key ∉ read.storageKeys) ∧
      CommonChainReadFree (bankTerminalColumnData bank) internal

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rows high low total before later : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rows high low outer)
  (ports : Ports outer total (seedActiveWidth high low))
  (scratch : CWriteRef outer (.finite 2)) {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type}
  [historyFinite : Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))
  (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
  (free : ReadbackResultKeysFree bank ports scratch)

private abbrev BankReadbackMask :=
  let column := bankTerminalColumnData bank
  CompletePointOutcome column.physical column.source (services := services) ×
    Bits (seedActiveWidth high low)

private def protected_bank_readback
    (entry : Store outer × (services.HiddenState × History))
    (mask : BankReadbackMask bank services) : ReadbackPhaseStores ports entry.1 mask.2 :=
  let stores := @actual_paid_phase_record_stores params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment spec Reference History historyFinite
    state clear entry mask
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let keep := @original_bank_keeps_read params capacity rows high low total outer bank ports
    scratch S _ digits services environment spec Reference History historyFinite state clear
  let observed : PaidPhaseReadAgreement stores entry.1 := fun position =>
    let read := CInputRef.storage (ports.results position).toCStorageRef
    let guards := free position
    (keep read guards.1 guards.2.1 guards.2.2 entry mask.1).down
  @ReadbackPhaseStores.mk outer total (seedActiveWidth high low) ports entry.1 mask.2
    stores observed

private def protected_bank_readout_trace
    (entry : Store outer × (services.HiddenState × History))
    (mask : BankReadbackMask bank services) :=
  let raw := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let readback := protected_bank_readback bank ports scratch coordinates services environment
    spec Reference state clear free entry mask
  have record : (raw.record entry mask).1 = readback.records.returned := by
    dsimp only [readback, protected_bank_readback, actual_paid_phase_record_stores, raw]
  let written := @readout_trace_on_returned_store outer total (seedActiveWidth high low)
    ports entry.1 (raw.record entry mask).1 mask.2
  PLift.up (written readback record)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
