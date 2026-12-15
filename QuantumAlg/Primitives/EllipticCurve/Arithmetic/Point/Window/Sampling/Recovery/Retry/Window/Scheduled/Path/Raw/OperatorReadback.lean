/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Operator.Transport
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Actual.Blocks

/-! # Read the raw measured bank operator on the exact scheduled retry entry. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma raw_fed_path_operator_reads_measured_blocks {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low))
    (scratch : CWriteRef outer (.finite 2)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (spec : ModulusSpec capacity) (Reference : Register) {History : Type} [Fintype History]
    (state : State outer (S.prod Reference) (services.HiddenState × History))
    (clear : ∀ bit, QuditShift.WireSupported (ports.wires bit) 0 state)
    {last : Circuit (Call.Control.model services) outer outer true}
    (same : (rawFedSourceHead bank ports scratch coordinates services environment Reference).code =
      last) :
    let transport := raw_fed_path_operator_transport bank ports scratch coordinates services
      environment spec Reference state clear same
    let measured := raw_fed_measured_window_blocks bank ports scratch coordinates services
      environment spec Reference state clear
    transport.raw = measured.operator :=
  rfl

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (spec : ModulusSpec capacity) (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
    services Reference index History state)

private def retry_scheduled_raw_operator_readback_at :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex total index
  let ctx := RetryContext base capacity scalarWidth empty
  let bank := retry_affine_bank base capacity scalarWidth empty params within odd nontrivial
    position
  let ports := retry_affine_ports base capacity scalarWidth empty params within odd nontrivial
    position
  let scratch := retryResetResult base capacity scalarWidth empty
  let coordinates := @chronologicalCutCoordinates total capacity position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  PLift.up (@raw_fed_path_operator_reads_measured_blocks params capacity _ _ _ total
    (windowSourceStart position) (windowSourceLater position) ctx bank ports scratch
    (PairedWindowSource total) coordinates services environment spec Reference History
    historyFinite state clear code same)

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
