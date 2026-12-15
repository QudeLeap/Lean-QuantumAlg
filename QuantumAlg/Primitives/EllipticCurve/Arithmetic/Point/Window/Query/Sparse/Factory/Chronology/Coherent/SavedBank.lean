/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Boundary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Naturality.Actual.Bank
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Sequence.Uniform.Step

/-! # Moving the untouched future preparation across the actual sparse point window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Query.Sparse.Sequence

noncomputable section

private abbrev savedSourceOperator {S Rest : Register} {active : Nat}
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    (tail : UnitaryOperator Rest) (Reference : Register) : UnitaryOperator (S.prod Reference) :=
  UnitaryOperator.prodTensor
    (UnitaryOperator.reindex partition.symm
      (UnitaryOperator.prodTensor (1 : UnitaryOperator (Qubits active)) tail))
    (1 : UnitaryOperator Reference)

private lemma reference_action_commutes_with_native
    {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Record : Type} [Fintype Record] (state : State ctx Reference Record)
    (physical : UnitaryOperator ctx.register) (operator : UnitaryOperator Reference) :
    ExecutionState.applyUnitary (state.applyUnitary (fun _ => referenceAction operator))
        (fun _ => UnitaryOperator.prodTensor physical (1 : UnitaryOperator Reference)) =
      ExecutionState.applyUnitary (state.applyUnitary (fun _ =>
        UnitaryOperator.prodTensor physical (1 : UnitaryOperator Reference)))
        (fun _ => referenceAction operator) := by
  apply state_unitary_commute
  unfold referenceAction
  rw [tensor_product, tensor_product, one_mul, mul_one, one_mul, mul_one]

private def seededNativeRotation {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    SeededBankOutput bank services Reference History :=
  (seededBankOutput bank services environment Reference state).applyUnitary (fun _ =>
    (bankTerminalColumnData bank).commonChainNativeDigitOperator (services := services)
      environment Reference)

private lemma finish_common_native_saved {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low : Nat} {ctx : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low ctx)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (operator : UnitaryOperator Reference) :
    finishCommonBank bank services environment Reference
        ((seededNativeRotation bank services environment Reference state).applyUnitary
          (fun _ => referenceAction operator)) =
      ((bank.commonCode services).execute environment Reference state).applyUnitary
        (fun _ => referenceAction operator) := by
  let column := bankTerminalColumnData bank
  let native := column.commonChainNativeDigitOperator (services := services) environment Reference
  let physical := Sequence.digitH column.source.sameWires column.source.stream (high + low)
    column.source.bounded
  let seeded := seededBankOutput bank services environment Reference state
  let entered := state.applyUnitary (fun _ => referenceAction operator)
  have advance := paid_bank_seed_reference_action bank services environment Reference operator state
  have swap := reference_action_commutes_with_native seeded (physical.matrix environment.quantum)
    operator
  have rotate : seededNativeRotation bank services environment Reference entered =
      ((seededNativeRotation bank services environment Reference state).applyUnitary
        (fun _ => referenceAction operator)) :=
    (congrArg (fun ready : SeededBankOutput bank services Reference History =>
      ready.applyUnitary (fun _ => native)) advance).trans swap
  have actual := finishCommonBank_native bank services environment Reference entered
  have covariance := bank.commonCode_reference_natural services environment Reference operator state
  exact (congrArg (finishCommonBank bank services environment Reference) rotate.symm).trans
    (actual.trans covariance)

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low totalBits before later : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer totalBits (seedActiveWidth high low))
  (scratch : CWriteRef outer (.finite 2))
  (wirePosition : ∀ bit, ports.wires bit = commonWindowWire bank bit)
  {S : Register}
  (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))

private abbrev sparseSavedSourceOperator :=
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  savedSourceOperator partition (sourceSavedTail before later) Reference

private def sparseFedBank :=
  let lifted := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let seeded := sparseSeededBoundary (S := S) bank ports scratch services environment Reference
    state
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let future := sourceFutureOperator (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let fed := ExecutionState.applyUnitary
    (seeded.applyUnitary (fun _ => sourcePreparationAction Reference future))
    (fun _ => selectedFeedOperator lifted partition Reference)
  finishCommonBank bank services environment (S.prod Reference) fed

include wirePosition in
private lemma sparse_fed_bank_eq_saved
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := seedActiveWidth high low) (later := later) coordinates state) :
    let input := sparseResetBeforeSeed (S := S) ports scratch services environment Reference state
    let operator := sparseSavedSourceOperator (S := S) (high := high) (low := low)
      (before := before) (later := later) coordinates Reference
    sparseFedBank (S := S) bank ports scratch coordinates services environment Reference state =
      ((bank.commonCode services).execute environment (S.prod Reference) input).applyUnitary
        (fun _ => referenceAction operator) := by
  intro input operator
  let seeded := sparseSeededBoundary (S := S) bank ports scratch services environment Reference
    state
  let native := (bankTerminalColumnData bank).commonChainNativeDigitOperator
    (services := services) environment (S.prod Reference)
  let rotated := seeded.applyUnitary (fun _ => native)
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let tail := sourceSavedTail before later
  have feed := actual_seed_boundary_feed (S := S) (before := before) (later := later)
    bank ports scratch wirePosition coordinates services environment Reference state future
  change SeedFeedStateEq _ partition Reference _ (UnitaryOperator.prodTensor tail 1)
    native seeded at feed
  unfold SeedFeedStateEq at feed
  have action := window_source_savedPreparation_reference
    (ctx := sparseSeededContext outer capacity high low) partition Reference tail
  have replaced := congrArg (finishCommonBank bank services environment (S.prod Reference))
    (feed.trans (congrArg (fun applied => rotated.applyUnitary (fun _ => applied)) action))
  exact replaced.trans
    (finish_common_native_saved bank services environment (S.prod Reference) input operator)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
