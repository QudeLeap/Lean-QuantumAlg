/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.NonGate.Reload
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Retry.QuantumCaps
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Resources.Schedule.NonGate
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.VerifiedFirstRound
import all QuantumAlg.Components.GateModel.Algorithm.Resources.Hybrid
import all QuantumAlg.Components.GateModel.Algorithm.Resources.NonGate.Retry

/-! # A path-independent literal event allowance for the entire three-round instance -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source
open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
open AlgorithmGate (NonGateBound)

private def openingPool : ResourcePool (StoredWordInput.model .empty) :=
  (SmallOrder.Preparation.envelope (StoredWordInput.model .empty) 256 256
      (SmallOrder.Preparation.windowBaseCount 256) + prepareLoadPool 256 +
    scopedSchedulePool) + checkerPool 256 256

private def paidPool :=
  NonGate.reloadPool 256 256 (Arithmetic.Point.Window.encoding 256).width +
    (scopedSchedulePool + checkerPool 256 256)

private def terminalPool := NonGate.terminal 256 256

private def threeRoundPool := (openingPool + ResourcePool.scale 2 paidPool) + terminalPool

/-- The gate coordinates use the tight audited caps. Other labels retain individual bounds. -/
def scopedEventAllowance : ResourcePool (StoredWordInput.model .empty) :=
  AlgorithmGate.gateEnvelope BitWord.model .empty 25700867624 81134896044 99272733288 +
    AlgorithmGate.nonGateEnvelope threeRoundPool

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (input : CInputRef base (Input.shape 256 256))

private lemma opening_bound :
    NonGateBound (p256ScopedVerifiedFirstRound base empty .empty input) openingPool := by
  let count := SmallOrder.Preparation.windowBaseCount 256
  have tested := NonGate.decision_bound base .empty count input
  have prepared := tested.seq (prepare_load_bound base 256 256 count empty)
  have rows := (cell_bound (ctx := Prepared base empty) 2 521).after_zero
    (first_schedule_nonGate base empty)
  have checked := first_checker_bound (originalRetainedRead base 256 256 empty input)
    (roundResults base 256 256 empty)
  exact (prepared.seq rows).seq checked

private lemma pending_bound :
    NonGateBound (p256ScopedLaterRound base empty .empty input) paidPool :=
  NonGate.pending_bound base 256 256 empty input SparseInstance.parameters p256_width p256_odd
    p256_nontrivial p256ScopedReflection (later_schedule_nonGate base empty)

private lemma three_round_bound :
    NonGateBound (p256ScopedRetryRun base empty .empty input 3).code threeRoundPool :=
  QuantumAlg.AlgorithmGate.NonGateBound.retry 2
    (opening_bound base empty input) (pending_bound base empty input)
    (NonGate.terminal_bound base 256 256 empty)

attribute [local irreducible] threeRoundPool

private lemma combine_charges {pre post : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model .empty) pre post)
    (pool : ResourcePool (StoredWordInput.model .empty))
    (caps : P256QuantumCaps code) (others : NonGateBound code pool)
    (path : code.Path) :
    code.resourcePool path ≤
      AlgorithmGate.gateEnvelope BitWord.model .empty 25700867624 81134896044 99272733288 +
        AlgorithmGate.nonGateEnvelope pool := by
  refine AlgorithmGate.complete_pool_le (code.resourcePool path) pool
    25700867624 81134896044 99272733288 ?_ (NonGateBound.filter_le others path)
  intro coordinate
  cases coordinate with
  | singleQubit => exact caps.singleQubit path
  | cnot => exact caps.cnot path
  | toffoli => exact caps.toffoli path

/-- No actual path is used to define the budget, including an unsupported classical path. -/
lemma p256ScopedRetryRun_events
    (path : (p256ScopedRetryRun base empty .empty input 3).code.Path) :
    (p256ScopedRetryRun base empty .empty input 3).code.resourcePool path ≤
      scopedEventAllowance :=
  combine_charges (p256ScopedRetryRun base empty .empty input 3).code threeRoundPool
    (p256ScopedRetryRun_three_quantum_caps base empty .empty input)
    (three_round_bound base empty input) path

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
