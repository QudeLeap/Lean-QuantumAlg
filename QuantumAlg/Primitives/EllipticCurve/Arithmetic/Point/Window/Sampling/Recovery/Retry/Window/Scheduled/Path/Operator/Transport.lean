/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Kernel.Projection

/-! # Measured operator transport for the actual scheduled retry path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Query.Sparse.Sequence ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private structure ScheduledPaidOperatorEquality where
  register : Register
  source : HilbertOperator register
  target : HilbertOperator register
  equal : source = target

/-- The raw operator and its equality with the actual scheduled operator at every outcome. -/
private structure PathKernelOperatorTransport {Entry Outcome : Type} {R : Register}
    (scheduled : Entry → Outcome → HilbertOperator R) where
  raw : Entry → Outcome → HilbertOperator R
  agrees (entry : Entry) (outcome : Outcome) : scheduled entry outcome = raw entry outcome

private def path_kernel_operator_transport {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {Reference : Register} {History Outcome : Type} [Fintype History] [Fintype Outcome]
    {state : State ctx Reference (model.HiddenState × History)}
    {first last : Circuit model ctx ctx true} (same : first = last)
    (before : PathKernel state first Outcome) :
    PathKernelOperatorTransport (path_kernel_operator (PathKernel.retype same before)) where
  raw := path_kernel_operator before
  agrees := retype_path_kernel_column same before

private def raw_fed_path_operator_transport {params : Arithmetic.Sparse.Parameters}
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
    let scheduled := retype_raw_fed_path_kernel bank ports scratch coordinates services
      environment spec Reference state clear (last := last) same
    PathKernelOperatorTransport (path_kernel_operator scheduled) :=
  let raw := raw_fed_source_path_kernel bank ports scratch coordinates services environment spec
    Reference state clear
  path_kernel_operator_transport same raw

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

/-- The exact code cast preserves the measured operator of every actual retry branch. -/
private def retry_scheduled_path_operator_transport_at :
    let scheduled := @retry_scheduled_path_operator_at base capacity scalarWidth empty params
      within odd nontrivial services environment spec Reference index History historyFinite state
      clear
    PathKernelOperatorTransport scheduled :=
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
  @raw_fed_path_operator_transport params capacity _ _ _ total (windowSourceStart position)
    (windowSourceLater position) ctx bank ports scratch (PairedWindowSource total) coordinates
    services environment spec Reference History historyFinite state clear code same

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
