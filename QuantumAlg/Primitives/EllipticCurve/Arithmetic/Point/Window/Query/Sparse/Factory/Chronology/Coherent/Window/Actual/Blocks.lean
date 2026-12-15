/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.ActualBankBlocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.InverseBlocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Readout.Blocks

/-! # Full actual same-record blocks of one coherent chronological measured window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open scoped BigOperators

noncomputable section

private def certified_window_inverse {ctx : RuntimeCtx .quantum} {total active : Nat}
    (ports : Ports ctx total active) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let code := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports
    MeasuredColumnBlocks (Store ctx × (services.HiddenState × History))
      (Store ctx × (services.HiddenState × (History × code.Path)))
      (Bits active) state where
  output := (liftedInverse (operations := BitWord.model) (services := services)
    (allowAllocation := true) ports).execute environment Reference state
  decide := Classical.decEq _
  record := Instrument.retainedRecord
    (inverseStoreRecord (operations := BitWord.model) (services := services) ports)
  operator entry outcome := sourceWindowKraus ports Reference entry.1 outcome
  actual := window_liftedInverse_source_record_matrix (operations := BitWord.model)
    (services := services) (allowAllocation := true) ports environment Reference state

private def raw_fed_measured_window_blocks {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low totalBits before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer totalBits (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state) :=
  let point := (actual_raw_fed_bank_blocks bank ports scratch coordinates services
    environment spec Reference state clear)
  let inverse := certified_window_inverse ports services environment (S.prod Reference)
    point.output
  let finish := complete_window_readout_retag (actualWindowResetCode ports scratch services)
    (bank.commonCode services) (sparseInverseCode (high := high) (low := low) ports services)
    environment (S.prod Reference) point.output
  certified_bank_readout point inverse finish

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
