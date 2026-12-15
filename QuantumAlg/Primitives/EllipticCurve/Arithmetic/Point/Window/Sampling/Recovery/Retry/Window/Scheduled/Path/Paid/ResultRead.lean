/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Raw.Phase
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Bank.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.Stores

/-! # Prior reads are preserved by the exact scheduled paid-record projection. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def ScheduledPathSeparatedResultKeys (work read : List StorageKey) : Prop :=
  ∀ key ∈ work, key ∉ read

private def ScheduledPathResultReadKeys {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low total : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low ctx)
    (ports : Ports ctx total (seedActiveWidth high low))
    (scratch : CWriteRef ctx (.finite 2)) : Prop :=
  let table := terminalTableFrame ctx capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  ∀ position : BitPosition total,
    let read := CInputRef.storage (ports.results position).toCStorageRef
    let readKeys := read.storageKeys
    let workKeys := bank.frame.workKeys
    let internal := feedback.2.transport.liftInput (table.2.transport.liftInput read)
    scratch.key ∉ readKeys ∧
      ScheduledPathSeparatedResultKeys workKeys readKeys ∧
      CommonChainReadFree (bankTerminalColumnData bank) internal

private abbrev ScheduledPathPaidReadEntry (outer : RuntimeCtx .quantum)
    (services : ClassicalOracleModel) (History : Type) : Type :=
  Store outer × (services.HiddenState × History)

private abbrev ScheduledPathPaidReadMask {params : Arithmetic.Sparse.Parameters}
    {capacity rows high low : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rows high low outer)
    (services : ClassicalOracleModel) : Type :=
  let column := bankTerminalColumnData bank
  CompletePointOutcome column.physical column.source (services := services) ×
    Bits (seedActiveWidth high low)

private def protected_reads_of_paid_agreement {ctx : RuntimeCtx .quantum}
    {total active : Nat} {ports : Ports ctx total active} {outcome : Bits active}
    (stores : PaidPhaseStores ports outcome) (original : Store ctx)
    (observed : PaidPhaseReadAgreement stores original) :
    PLift (@ScheduledPathProtectedReads ctx total active ports original stores.paid) :=
  let preserved : @ScheduledPathProtectedReads ctx total active ports original stores.paid :=
    fun cell _ => observed cell
  @PLift.up _ preserved

attribute [local irreducible] Circuit.execute Circuit.pathFintype

section PaidRecord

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

variable (keys : ScheduledPathResultReadKeys bank ports scratch)

variable (entry : ScheduledPathPaidReadEntry outer services History)

variable (mask : ScheduledPathPaidReadMask bank services)

private def raw_fed_path_paid_protected_reads :=
  let stores := @actual_paid_phase_record_stores params capacity rows high low total before later
    outer bank ports scratch S coordinates services environment spec Reference History historyFinite
    state clear entry mask
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let stable := @original_bank_keeps_read params capacity rows high low total outer bank ports
    scratch S _ digits services environment spec Reference History historyFinite state clear
  let observed : PaidPhaseReadAgreement stores entry.1 :=
    fun cell =>
      let read := CInputRef.storage (ports.results cell).toCStorageRef
      let free := keys cell
      (stable read free.1 free.2.1 free.2.2 entry mask.1).down
  @protected_reads_of_paid_agreement outer total (seedActiveWidth high low) ports _
    stores entry.1 observed

end PaidRecord

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
