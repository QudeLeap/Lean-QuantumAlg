/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Reset

/-! # Mathematical source feed on arbitrary inputs to the same complete measured window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source Query.Sparse.Sequence

noncomputable section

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

private abbrev beforeSourceOperator :=
  UnitaryOperator.prodTensor
    (sourceFutureOperator (S := S) (before := before) (active := seedActiveWidth high low)
      (later := later) coordinates) (1 : UnitaryOperator Reference)

private abbrev ResetSeedOutput (History : Type) [Fintype History] :=
  SeededBankOutput bank services (S.prod Reference)
    (History × (actualWindowResetCode ports scratch services).Path)

private def resetSeedAt (state : State outer (S.prod Reference) (services.HiddenState × History)) :
    ResetSeedOutput (S := S) bank ports scratch services Reference History :=
  let current := sparseResetBeforeSeed (S := S) ports scratch services environment Reference state
  seededBankOutput bank services environment (S.prod Reference) current

private lemma sparse_reset_seed_reference_action (operator : UnitaryOperator (S.prod Reference)) :
    let input := state.applyUnitary (fun _ => referenceAction operator)
    let seeded := resetSeedAt (S := S) bank ports scratch services environment Reference state
    resetSeedAt (S := S) bank ports scratch services environment Reference input =
      seeded.applyUnitary (fun _ => referenceAction operator) := by
  intro input seeded
  let current := sparseResetBeforeSeed (S := S) ports scratch services environment Reference state
  have reset := actual_window_reset_reference_natural ports scratch services environment
    (S.prod Reference) operator state
  have paid := paid_bank_seed_reference_action bank services environment (S.prod Reference)
    operator current
  exact (congrArg (seededBankOutput bank services environment (S.prod Reference)) reset).trans paid

private def feedPreparedSeed
    (seeded : ResetSeedOutput (S := S) bank ports scratch services Reference History) :=
  let lifted := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let partition := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let fed := seeded.applyUnitary (fun _ => selectedFeedOperator lifted partition Reference)
  let paid := finishCommonBank bank services environment (S.prod Reference) fed
  completeWindowReadout (actualWindowResetCode ports scratch services) (bank.commonCode services)
    (sparseInverseCode ports services) environment (S.prod Reference) paid

private def sparseRawFedMeasured :=
  feedPreparedSeed (S := S) bank ports scratch coordinates services environment Reference
    (resetSeedAt (S := S) bank ports scratch services environment Reference state)

private lemma sparse_raw_fed_prepared :
    let prepare := beforeSourceOperator (S := S) (high := high) (low := low)
      (before := before) (later := later) coordinates Reference
    sparseRawFedMeasured (S := S) bank ports scratch coordinates services environment Reference
        (state.applyUnitary (fun _ => referenceAction prepare)) =
      sparseFedMeasured (S := S) bank ports services environment Reference scratch coordinates
        state := by
  intro prepare
  have seed := sparse_reset_seed_reference_action (S := S)
    bank ports scratch services environment Reference state prepare
  exact congrArg (feedPreparedSeed (S := S) bank ports scratch coordinates services environment
    Reference) seed

include wirePosition in
private lemma sparse_raw_fed_step_law
    (future : FutureZeroSupported (S := S) (Reference := Reference) (before := before)
      (active := seedActiveWidth high low) (later := later) coordinates state) :
    let reset := actualWindowResetCode ports scratch services
    let tail := (bank.commonCode services).seq (sparseInverseCode ports services)
    let prepare := beforeSourceOperator (S := S) (high := high) (low := low)
      (before := before) (later := later) coordinates Reference
    let saved := sparseSavedSourceOperator (S := S) (high := high) (low := low)
      (before := before) (later := later) coordinates Reference
    sparseRawFedMeasured (S := S) bank ports scratch coordinates services environment Reference
        (state.applyUnitary (fun _ => referenceAction prepare)) =
      ((reset.seq tail).execute environment (S.prod Reference) state).applyUnitary
        (fun _ => referenceAction saved) := by
  intro reset tail prepare saved
  exact (sparse_raw_fed_prepared (S := S) bank ports scratch coordinates services environment
    Reference state).trans (sparse_fed_measured_eq_saved (S := S) (before := before)
      (later := later) bank ports services environment Reference scratch wirePosition coordinates
      state future)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
