/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Preparation.Bank.Future
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Preparation.Bank.Native

/-! # The actual sparse reset, allocated builder and Seed establish both zero restrictions -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source
open Query.Sparse.Sequence

noncomputable section

private abbrev sourceSavedRegister (before later : Nat) := (Qubits before).prod (Qubits later)

private abbrev seedActiveWidth (high low : Nat) : Nat := Nat.succ (Nat.add high low)

private abbrev sourceSegmentPartition
    {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index) :
    S.Index ≃ (Qubits active).Index × (sourceSavedRegister before later).Index :=
  coordinates.trans (segmentPartition before active later)

private def SeedBoundaryDoubleZero {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} {S Rest : Register}
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)
    {Record : Type} [Fintype Record] (state : State ctx (S.prod Reference) Record) : Prop :=
  ∀ record label, ¬ doubleZero ports partition Reference label →
    (state.block record).matrix label label = 0

private lemma future_and_physical_zero
    {ctx : RuntimeCtx .quantum} {totalBits before active later : Nat} {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (ports : Ports ctx totalBits active) (Reference : Register)
    {Record : Type} [Fintype Record] (state : State ctx (S.prod Reference) Record)
    (physical : WindowProgramData.PhysicalZeroSupported ports (S.prod Reference) state)
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before) (active
      := active) (later := later)
      coordinates state) :
    SeedBoundaryDoubleZero ports
      (coordinates.trans (segmentPartition before active later)) Reference state := by
  intro record label missing
  by_cases clear :
      (bankCoordinates ports.wires ports.qubits label.1).1 = Partner.zeroBits active
  · apply future record label
    intro remaining
    exact missing ⟨clear, futureZero_selected (beforeWidth := before) (active := active) (later
      := later)
      (coordinates label.2.1) remaining⟩
  · exact physical record label clear

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low totalBits before later : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer totalBits (high + low + 1))
  (scratch : CWriteRef outer (.finite 2))
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + ((high + low + 1) + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))

private abbrev sparseResetBeforeSeed :=
  (actualWindowResetCode ports scratch services).execute environment (S.prod Reference) state

private abbrev sparseSeededBoundary :=
  paidBankSeededState bank services environment (S.prod Reference)
    (sparseResetBeforeSeed (S := S) ports scratch services environment Reference state)

private abbrev sparseSeededContext (outer : RuntimeCtx .quantum) (capacity high low : Nat) :=
  (terminalFeedbackFrame (terminalTableFrame outer capacity high low).1 capacity low).1

private def sparseSeedBoundaryPorts :
    Ports (sparseSeededContext outer capacity high low) totalBits (seedActiveWidth high low) :=
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  actualWindowPortsTransport
    (actualWindowPortsTransport ports table.2.transport table.2.layoutWires)
    feedback.2.transport feedback.2.layoutWires

private lemma sparseSeededBoundary_future
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := seedActiveWidth high low) (later := later) coordinates state) :
    FutureZeroSupported (Physical := (sparseSeededContext outer capacity high low).register)
      (S := S) (Reference := Reference) (before := before) (active := seedActiveWidth high low)
      (later := later) coordinates
      (sparseSeededBoundary (S := S) bank ports scratch services environment Reference state) := by
  let permitted := futureZeroOnReference (before := before) (active := seedActiveWidth high low)
    (later := later) coordinates Reference
  have afterReset := actual_window_reset_reference_supported ports scratch services environment
    (S.prod Reference) permitted state future
  exact paid_bank_seed_future_supported (before := before) (active := seedActiveWidth high low)
    (later := later) bank coordinates services environment
      Reference (sparseResetBeforeSeed (S := S) ports scratch services environment Reference state)
      afterReset

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
