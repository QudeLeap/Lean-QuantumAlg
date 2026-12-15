/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Rows.PhysicalWindow

/-! # Actual repeated windows preserve every original paid operand row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
  (witness : Input.Witness capacity scalarWidth)
  (row : WindowIndex (scalarWidth + 4))

private abbrev observedRetryOperand :=
  retryPaidTableOperand base capacity scalarWidth empty params within odd nontrivial row

private abbrev observedRetryOperandKeys :=
  let selected := observedRetryOperand base capacity scalarWidth empty params within odd
    nontrivial row
  selected.storageKeys

private def RetryWindowKeepsPaidRow (index : WindowIndex (scalarWidth + 4)) : Prop :=
  CircuitReadSupport environment
    (observedRetryOperand base capacity scalarWidth empty params within odd nontrivial row)
    (RetryPaidOperandDomain capacity scalarWidth witness row)
    (retryWindow base capacity scalarWidth empty params within odd nontrivial services index)

-- The per-window proof combines reset and output-cell exclusions with paid reads.
private lemma retry_window_keeps_paid_operand (modulus : ModulusSpec capacity)
    (resetFree : (retryResetResult base capacity scalarWidth empty).key ∉
      observedRetryOperandKeys base capacity scalarWidth empty params within odd nontrivial row)
    (resultsFree : ∀ position, (retryResult base capacity scalarWidth empty position).key ∉
      observedRetryOperandKeys base capacity scalarWidth empty params within odd nontrivial row)
    (index : WindowIndex (scalarWidth + 4)) :
    RetryWindowKeepsPaidRow base capacity scalarWidth empty params within odd nontrivial
      environment witness row index := by
    let observed := observedRetryOperand base capacity scalarWidth empty params within odd
      nontrivial row
    let valid := RetryPaidOperandDomain capacity scalarWidth witness row
    let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
    let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
    let scratch := retryResetResult base capacity scalarWidth empty
    let work := retry_division_operands_work_free base capacity scalarWidth empty params within
      odd nontrivial index row
    let readout := ports_output_keys_avoid ports observed.storageKeys resultsFree
    exact physical_window_keeps_read bank ports scratch environment modulus observed valid
      resetFree work readout

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
