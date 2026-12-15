/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Hadamard.Preparation.State

/-! # The remaining mathematical source replaces the one actual sparse H at its Seed boundary -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Query.Sparse.Sequence

noncomputable section

private abbrev sourceFutureOperator
    {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index) :
    UnitaryOperator S :=
  UnitaryOperator.reindex coordinates.symm (futurePreparation before (active + later))

private abbrev sourceSavedTail (before later : Nat) :
    UnitaryOperator (sourceSavedRegister before later) :=
  UnitaryOperator.prodTensor (1 : UnitaryOperator (Qubits before)) (uniformPreparation later)

private def SeedFeedStateEq {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} {S Rest : Register}
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)
    (future : UnitaryOperator S) (tail : UnitaryOperator (Rest.prod Reference))
    (native : UnitaryOperator (ctx.register.prod (S.prod Reference)))
    {Record : Type} [Fintype Record] (seeded : State ctx (S.prod Reference) Record) : Prop :=
  ExecutionState.applyUnitary
      (seeded.applyUnitary (fun _ => sourcePreparationAction Reference future))
      (fun _ => selectedFeedOperator ports partition Reference) =
    ExecutionState.applyUnitary (seeded.applyUnitary (fun _ => native))
      (fun _ => savedPreparation partition Reference tail)

/-- One future support proof supplies both preparation factorization and selected zeros. -/
private lemma seed_feed_of_support {ctx : RuntimeCtx .quantum}
    {totalBits before active later : Nat} {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (ports : Ports ctx totalBits active)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (native : UnitaryOperator (ctx.register.prod (S.prod Reference)))
    {Record : Type} [Fintype Record] (state : State ctx (S.prod Reference) Record)
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := active) (later := later) coordinates state)
    (physical : WindowProgramData.PhysicalZeroSupported ports (S.prod Reference) state)
    (same : state.applyUnitary (fun _ => native) =
      state.applyUnitary (fun _ =>
        WindowProgramData.placedPreparationUnitary ports environment (S.prod Reference))) :
    SeedFeedStateEq ports (sourceSegmentPartition (S := S) (before := before)
      (active := active) (later := later) coordinates) Reference
      (sourceFutureOperator (S := S) (before := before) (active := active) (later := later)
        coordinates)
      (UnitaryOperator.prodTensor (sourceSavedTail before later) (1 : UnitaryOperator Reference))
      native state := by
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := active) (later := later) coordinates
  let remaining := sourceFutureOperator (S := S) (before := before)
    (active := active) (later := later) coordinates
  let tail := UnitaryOperator.prodTensor (sourceSavedTail before later)
    (1 : UnitaryOperator Reference)
  have factor := FuturePreparationFactors.of_support (ctx := ctx) (before := before)
    (active := active) (later := later) coordinates Reference state future
  have zeros := future_and_physical_zero (S := S) (before := before) (later := later)
    coordinates ports Reference state physical future
  have feed := source_feed_at_seed_boundary (S := S) (Rest := sourceSavedRegister before later)
    ports partition environment Reference remaining tail state factor zeros
  exact feed.trans (congrArg (fun current => current.applyUnitary
    (fun _ => savedPreparation partition Reference tail)) same.symm)

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low totalBits before later : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer totalBits (high + low + 1))
  (scratch : CWriteRef outer (.finite 2))
  (wirePosition : ∀ bit, ports.wires bit = commonWindowWire bank bit)
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + ((high + low + 1) + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))

private def SparseSeedFeedAgreement : Prop :=
  let lifted := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let seeded := sparseSeededBoundary (S := S) bank ports scratch services environment Reference
    state
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let future := sourceFutureOperator (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let tail := UnitaryOperator.prodTensor (sourceSavedTail before later) (1 : UnitaryOperator
    Reference)
  let native := (bankTerminalColumnData bank).commonChainNativeDigitOperator
    (services := services) environment (S.prod Reference)
  SeedFeedStateEq lifted partition Reference future tail native seeded

include wirePosition in
private lemma actual_seed_boundary_feed
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := seedActiveWidth high low)
      (later := later) coordinates state) :
    SparseSeedFeedAgreement bank ports scratch coordinates services environment Reference state :=
  let finiteHistory : Fintype History := inferInstance
  let combined := S.prod Reference
  let afterSeed := @sparseSeededBoundary_future
    params capacity rowCount high low totalBits before later outer bank ports scratch
    S coordinates services environment Reference History finiteHistory state future
  let physical := @actual_reset_bank_physical_zero_supported
    params capacity rowCount high low totalBits outer bank ports scratch wirePosition
    services environment combined History finiteHistory state
  let same := @actual_reset_bank_native_preparation
    params capacity rowCount high low totalBits outer bank ports scratch wirePosition
    services environment combined History finiteHistory state
  seed_feed_of_support (S := S) (ctx := sparseSeededContext outer capacity high low)
    (before := before) (active := seedActiveWidth high low) (later := later) coordinates
    (sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports)
    environment.quantum Reference
    ((bankTerminalColumnData bank).commonChainNativeDigitOperator
      (services := services) environment combined)
    (sparseSeededBoundary (S := S) bank ports scratch services environment Reference state)
    afterSeed physical same

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
