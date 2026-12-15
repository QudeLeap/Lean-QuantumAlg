/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Retained.Writes
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Phase.StoreAlignment

/-! # Fixed result-array reads through the exact named paid bank Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

section Bank

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount high low total start : Nat} {ctx : RuntimeCtx .quantum}
  (bank : BankScopeProgramData params capacity rowCount high low ctx)
  (fit : start + seedActiveWidth high low ≤ total) {S Rest : Register}
  (partition : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)

variable {History : Type} [historyFinite : Fintype History]
  (state : State (RetainedReadoutCtx ctx total) (S.prod Reference)
    (services.HiddenState × History))
  (clear : RetainedReadoutClear bank fit state)

private def named_paid_bank_store :=
  let retained := retainWindowBankData bank total
  let ports := retainedWindowPorts bank total start fit
  let scratch := retained_readout_scratch ctx total
  let point := raw_fed_bank_partition_blocks retained ports scratch partition services
    environment spec Reference state clear
  fun entry outcome => (point.record entry outcome).1

private def bank_result_at_coordinate (position : BitPosition total)
    (entry : RetainedReadoutEntry ctx total services History)
    (mask : SparsePhaseOutcome bank total services) :=
  let keep := @retained_bank_preserves_result params capacity rowCount high low total start
    ctx bank fit S Rest partition services environment spec Reference History historyFinite
    state clear position
  PLift.up (keep entry mask.1)

end Bank

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
