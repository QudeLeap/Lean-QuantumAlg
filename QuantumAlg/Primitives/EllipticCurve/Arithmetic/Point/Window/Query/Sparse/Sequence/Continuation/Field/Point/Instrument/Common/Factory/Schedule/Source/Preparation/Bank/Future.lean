/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Source.Reference.Hadamard
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reset.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Seed
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Segments.Transport

/-! # Factorization of the future source preparation on the post-Seed state -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

open Execution
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

namespace Query.Sparse.Source

private def futureZeroOnReference
    {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (Reference : Register) (index : (S.prod Reference).Index) : Prop :=
  futureZero before (active + later) (coordinates index.1)

private def FutureZeroSupported
    {Physical S Reference : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    {Record : Type} [Fintype Record]
    (state : ExecutionState Record (Physical.prod (S.prod Reference))) : Prop :=
  ∀ record basis,
    ¬futureZeroOnReference (before := before) (active := active) (later := later)
      coordinates Reference basis.2 → (state.block record).matrix basis basis = 0

/-- The source preparation on a complete state separates the current source and its saved tail. -/
private def FuturePreparationFactors
    {ctx : RuntimeCtx .quantum} {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (Reference : Register) {Record : Type} [Fintype Record]
    (state : ExecutionState Record (ctx.register.prod (S.prod Reference))) : Prop :=
  state.applyUnitary (fun _ => sourcePreparationAction (ctx := ctx) Reference
      (UnitaryOperator.reindex coordinates.symm (futurePreparation before (active + later)))) =
    (state.applyUnitary (fun _ =>
      referencePreparation (coordinates.trans (segmentPartition before active later))
        Reference)).applyUnitary
        (fun _ => savedPreparation
          (coordinates.trans (segmentPartition before active later)) Reference
            (UnitaryOperator.prodTensor
              (UnitaryOperator.prodTensor (1 : UnitaryOperator (Qubits before))
                (uniformPreparation later)) (1 : UnitaryOperator Reference)))

private lemma FuturePreparationFactors.of_support
    {ctx : RuntimeCtx .quantum} {S : Register} {before active later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (Reference : Register) {Record : Type} [Fintype Record]
    (state : ExecutionState Record (ctx.register.prod (S.prod Reference)))
    (supported : FutureZeroSupported
      (before := before) (active := active) (later := later) coordinates state) :
    FuturePreparationFactors (ctx := ctx) (before := before) (active := active) (later := later)
      coordinates Reference state :=
  window_source_future_transport_state coordinates Reference state supported

private def paidBankSeededState
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat}
    {outer : RuntimeCtx .quantum}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :=
  let source := actualBankSeedHSource data services environment Reference state
  (Seed.code (services := services) source.physical).execute
    source.environment Reference source.state

private lemma paid_bank_seed_future_supported
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth before active later : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (supported : FutureZeroSupported
      (before := before) (active := active) (later := later)
      coordinates state) :
    FutureZeroSupported
      (before := before) (active := active) (later := later)
      coordinates (paidBankSeededState data services environment (S.prod Reference) state) := by
  let allowed := futureZeroOnReference (before := before)
    (active := active) (later := later) coordinates Reference
  exact actual_bank_h_input_reference_supported data services environment
    (S.prod Reference) state allowed supported

/-- Specialize the complete factor statement to the actual allocated Seed output. -/
private def PaidBankSeedFutureFactors
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth before active later : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History)) : Prop :=
  let table := Sequence.terminalTableFrame outer capacity highRemaining lowWidth
  let feedback := Sequence.terminalFeedbackFrame table.1 capacity lowWidth
  FuturePreparationFactors (ctx := feedback.1) (before := before)
    (active := active) (later := later) coordinates Reference
    (paidBankSeededState data services environment (S.prod Reference) state)

private lemma paid_bank_seed_future_factors
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth before active later : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (supported : FutureZeroSupported
      (before := before) (active := active) (later := later)
      coordinates state) :
    PaidBankSeedFutureFactors (before := before) (active := active) (later := later)
      data coordinates services environment Reference state :=
  FuturePreparationFactors.of_support
    (before := before) (active := active) (later := later)
    coordinates Reference (paidBankSeededState data services environment (S.prod Reference) state)
    (paid_bank_seed_future_supported (before := before) (active := active) (later := later)
      data coordinates services environment Reference state supported)

/-- Actual reset, paid table, feedback and Seed preserve the source restriction required
for factorization, on every complete history of the same state. -/
lemma actual_reset_bank_seed_future_factors
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth totalBits before active later : Nat}
    {outer : RuntimeCtx .quantum} {S : Register}
    (data : Sequence.BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
    (ports : Ports outer totalBits (highRemaining + lowWidth + 1))
    (scratch : CWriteRef outer (.finite 2))
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (futureSupported : FutureZeroSupported
      (before := before) (active := active) (later := later)
      coordinates state) :
    let resetState := (actualWindowResetCode ports scratch services).execute environment
      (S.prod Reference) state
    PaidBankSeedFutureFactors (before := before) (active := active) (later := later)
      data coordinates services environment Reference resetState := by
  intro resetState
  let allowed := futureZeroOnReference (before := before)
    (active := active) (later := later) coordinates Reference
  exact paid_bank_seed_future_factors (before := before) (active := active) (later := later)
    data coordinates services environment Reference resetState
    (actual_window_reset_reference_supported ports scratch services
      environment (S.prod Reference) allowed state futureSupported)

end Query.Sparse.Source

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
