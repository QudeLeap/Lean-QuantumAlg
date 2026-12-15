/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks

/-! # The checked retained blocks belong to the same raw-fed chronological execution -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low totalBits : Nat} {outer : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low outer)
  (ports : Ports outer totalBits (seedActiveWidth high low))
  (scratch : CWriteRef outer (.finite 2)) {S : Register}
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
  (state : State outer (S.prod Reference) (services.HiddenState × History))
  (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)

private def literal_rotated_head {Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index) :=
  let copied := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let ready := resetSeedAt bank ports scratch services environment Reference state
  ready.applyUnitary (fun _ => selectedFeedOperator copied digits Reference)

private def fed_head_output_eq {Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index) :=
  let head := actual_supported_fed_head_operator bank ports scratch digits services
    environment spec Reference state clear
  let expected := literal_rotated_head bank ports scratch services environment Reference state
    digits
  PLift.up (show head.output = expected from rfl)

private def bank_output_eq_at_head {Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index) :=
  let reset := actualWindowResetCode ports scratch services
  let ResetHistory := History × reset.Path
  let head := actual_supported_fed_head_operator bank ports scratch digits services
    environment spec Reference state clear
  measured_bank_output_at_rotated_head bank services environment (S.prod Reference)
    (History := ResetHistory) state head

private def fed_bank_output_eq {Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index) :=
  let start := (fed_head_output_eq bank ports scratch services environment spec Reference state
    clear digits).down
  let bankEq := (bank_output_eq_at_head bank ports scratch services environment spec Reference
    state clear digits).down
  PLift.up (bankEq.trans (congrArg (finishCommonBank bank services environment (S.prod Reference))
    start))

private def raw_fed_window_matrix_output {before later : Nat}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let kernel := raw_fed_measured_window_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let point := actual_raw_fed_bank_blocks bank ports scratch coordinates services
    environment spec Reference state clear
  let finish := completeWindowReadout (actualWindowResetCode ports scratch services)
    (bank.commonCode services) (sparseInverseCode ports services) environment (S.prod Reference)
    (History := History)
  let projected : kernel.output = finish point.output := rfl
  let same := (fed_bank_output_eq bank ports scratch services environment spec Reference state
    clear digits).down
  PLift.up (projected.trans (congrArg finish same))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
