/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Work

/-! # The actual later windows retain their original input and newly paid offset -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open PreparedReset

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma retry_workKeys_avoid {shape : CShape} (input : CInputRef base shape)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    let current := retryWindowData base capacity scalarWidth empty params within odd
      nontrivial index
    KeysSeparated current.frame.workKeys
      (retryBorrowedInput base capacity scalarWidth empty input).storageKeys := by
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let resident := retainWindowBankData bank (scalarWidth + 4)
  let lift := retryTransport base capacity scalarWidth empty
  let current := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let borrowed := originalRetainedRead base capacity scalarWidth empty input
  have free := retained_retry_work_free base capacity scalarWidth empty params within odd
    nontrivial input index
  exact transported_work_free lift resident.frame current.frame rfl borrowed free

private lemma retry_reset_avoids_input {shape : CShape} (input : CInputRef base shape) :
    (retryResetResult base capacity scalarWidth empty).key ∉
      (retryBorrowedInput base capacity scalarWidth empty input).storageKeys := by
  unfold retryResetResult retryBorrowedInput
  rw [Transport.liftWrite_key, Transport.liftInput_storageKeys]
  exact MeasurementCells.reference_not_mem_liftInput 2
    (originalPreparedRead base capacity scalarWidth empty input)
    (retryPositionsCount scalarWidth) 0

private lemma retry_results_avoid_input {shape : CShape} (input : CInputRef base shape) :
    ∀ position, (retryResult base capacity scalarWidth empty position).key ∉
      (retryBorrowedInput base capacity scalarWidth empty input).storageKeys := by
  intro pos
  unfold retryResult retryBorrowedInput
  rw [Transport.liftWrite_key, Transport.liftInput_storageKeys]
  exact retained_results_avoid_lifted_input (scalarWidth + 4)
    (originalPreparedRead base capacity scalarWidth empty input) pos

variable {services : ClassicalOracleModel}
  (environment : (Call.Control.model services).Environment)

private lemma retry_window_keeps_borrowed (modulus : ModulusSpec capacity)
    {shape : CShape} (input : CInputRef base shape) (valid : shape.Value → Prop)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    CircuitReadSupport environment (retryBorrowedInput base capacity scalarWidth empty input)
      valid (retryWindow base capacity scalarWidth empty params within odd nontrivial
        services index) := by
  let observed := retryBorrowedInput base capacity scalarWidth empty input
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  let ports := retryWindowPorts base capacity scalarWidth empty params within odd nontrivial index
  let resetCell := retryResetResult base capacity scalarWidth empty
  have reset : CircuitReadSupport environment observed valid
      (actualWindowResetCode ports resetCell services) := by
    intro Reference History _ state kept
    exact actual_window_reset_preserves_reads observed valid services environment ports resetCell
      (retry_reset_avoids_input base capacity scalarWidth empty input) state kept
  have point := actual_common_bank_reads bank environment modulus observed valid
    (retry_workKeys_avoid base capacity scalarWidth empty params within odd nontrivial input index)
  have resultFree : ∀ bit, (ports.output bit).key ∉ observed.storageKeys :=
    ports_output_keys_avoid ports observed.storageKeys
      (retry_results_avoid_input base capacity scalarWidth empty input)
  have inverse := inverse_circuit_preserves_reads ports environment observed valid resultFree
  let seq := circuit_seq_read_support (allowAllocation := true) environment observed valid
  exact seq _ _ reset (seq _ _ point inverse)

private lemma retry_windows_keep_borrowed (modulus : ModulusSpec capacity)
    {shape : CShape} (input : CInputRef base shape) (valid : shape.Value → Prop) :
    let window := retryWindow base capacity scalarWidth empty params within odd nontrivial services
    CircuitReadSupport environment (retryBorrowedInput base capacity scalarWidth empty input)
      valid (Sampling.sequenceCode window (Sampling.schedule (scalarWidth + 4))) :=
  sequence_keeps_borrowed_reads environment _ valid _
    (retry_window_keeps_borrowed base capacity scalarWidth empty params within odd
      nontrivial environment modulus input valid) (Sampling.schedule (scalarWidth + 4))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
