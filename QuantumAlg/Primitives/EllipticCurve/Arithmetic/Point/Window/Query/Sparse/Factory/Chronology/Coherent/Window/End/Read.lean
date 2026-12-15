/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.InverseColumn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome

/-! # All actual return cells come from the original bank record and native inverse outcomes -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def lift_paid_window_store
    {ctx : RuntimeCtx .quantum} {total active : Nat} (ports : Ports ctx total active)
    (measured : Bits active) (paid returned : Store ctx)
    (same : returned = outcomeStore active ports paid measured) :
    PLift (returned = outcomeStore active ports paid measured) :=
  PLift.up same

private def window_record_store
    {Paid Measured Hidden StoreType : Type}
    (record : Paid × Measured → StoreType × Hidden) (paid : Paid) (measured : Measured) :
    StoreType :=
  (record (paid, measured)).1

private def actual_paid_window_store
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    (entry : Store outer × (services.HiddenState × History))
    (outcome :
      let column := bankTerminalColumnData bank
      CompletePointOutcome column.physical column.source (services := services))
    (measured : Bits (seedActiveWidth high low)) :=
  let liftStore := @lift_paid_window_store outer total _ ports measured
  let point := actual_raw_fed_bank_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let actual := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let store := (point.record entry outcome).1
  let law := inverseStoreRecord_store (operations := BitWord.model) (services := services)
    ports store measured
  let recordAtEntry := actual.record entry
  let returned := @window_record_store _ _ _ (Store outer) recordAtEntry outcome measured
  liftStore store returned law

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
