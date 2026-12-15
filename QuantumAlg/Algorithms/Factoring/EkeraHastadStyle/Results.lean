/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Statistics
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.KeyGeneration.Specification
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.QuantumTime
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Cleanup.SpaceCoordinates
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Success.Specification
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Decode
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Interface
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Contract
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.KeyAverage
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space.Coordinates
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Space.Literal
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Layout
import all QuantumAlg.Core.Base.Accounting.Context
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Same-run Ekerå–Håstad success and resource results

One internally prepared bank carries the original two exponent registers and
modulus-width XOR target. Sixteen actual samples share each retained parameter;
later samples reset the same bank. Actual recovery and first-accepted selection
operate on the stored observations. The external reference and every borrowed
caller entry are preserved jointly. Key generation is a theorem-side average
of this same execution, outside the circuit resource ledger.

The RSA reduction is [EH17, source.tex:878-966]. The source quantum state and
measurement law are [E23, arxiv-v5.tex:218-299]; lattice post-processing is
[E23, arxiv-v5.tex:329-355]. The exact named query and QFT construction observations survive
bank reuse. Actual resets, result packing and reused classical storage have
separate complete native allowances, not the former oracle-only depth ledger.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle

open Canonical Canonical.OracleModel

open Native.Declared.Retry hiding callerContext
open Native.Declared.StoredOperands

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

/-- The same uniform borrowed-modulus run, with an explicit caller context. -/
public def algorithm (N : Nat) (η : Real) :
    Algorithm (Native.Declared.model N) (callerContext base N)
      (Finite.context (callerContext base N) (callerContext_empty base noQuantum N) N
        (NativeFiniteRetry.Calibration.retryCount η))
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  borrowedAlgorithm base noQuantum N (NativeFiniteRetry.Calibration.retryCount η)

/-- The named algorithm runs the circuit used by the query, gate and classical counts. -/
public lemma algorithm_run (N : Nat) (η : Real) :
    (algorithm base noQuantum N η).run =
      storedRun base noQuantum N (NativeFiniteRetry.Calibration.retryCount η) := by rfl

/-- The completed run keeps the original calibrated count and bank reuse. -/
public def completedAlgorithm (N : Nat) (η : Real) :
    Algorithm (Native.Declared.model N) (callerContext base N)
      (Finite.context (callerContext base N) (callerContext_empty base noQuantum N) N
        (NativeFiniteRetry.Calibration.retryCount η))
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  algorithm base noQuantum N η

/-- The calibrated resource and success contract for the completed borrowed run. -/
public def calibratedProblem (N : Nat) (η : Real) :
    Problem (Native.Declared.model N) (callerContext base N)
      (Finite.context (callerContext base N) (callerContext_empty base noQuantum N) N
        (NativeFiniteRetry.Calibration.retryCount η))
      (LatticeBatchRecoveryOutput.OutputShape N) :=
  borrowedProblem base noQuantum N (NativeFiniteRetry.Calibration.retryCount η)

/-- The actual calibrated execution solves its source and resource specifications. -/
public lemma algorithm_solves (N : Nat) (η : Real) :
    Algorithm.Solves (algorithm base noQuantum N η) (calibratedProblem base noQuantum N η) :=
  borrowedAlgorithm_solves base noQuantum N (NativeFiniteRetry.Calibration.retryCount η)

/-- The original ordered key law followed by the actual borrowed-modulus execution. -/
public def completedKeygenOutput (bitWidth : Nat)
    (nonempty : Nonempty (RSA.RSAKeyPairBits bitWidth))
    (η : Real) {Reference : Register}
    (inputs : (pair : RSA.RSAKeyPairBits bitWidth) →
      Execution.OracleInput (Native.Declared.model pair.modulus).classicalOracles
        (callerContext base pair.modulus) Reference) : PMF (Nat × Nat × Option Nat) :=
  borrowedKeygenOutputDistribution base noQuantum bitWidth nonempty
    (NativeFiniteRetry.Calibration.retryCount η) inputs

/-- The original eventual ordered-key success property for the same completed run. -/
@[expose] public def CompletedAsymptoticKeygenSuccess (η : Real) : Prop :=
  ∀ᶠ bitWidth in Filter.atTop,
    ∀ nonempty : Nonempty (RSA.RSAKeyPairBits bitWidth),
      RSA.GeneratorOrder.effectiveCutoffBits ≤ bitWidth →
      ∀ (Reference : Register)
        (inputs : (pair : RSA.RSAKeyPairBits bitWidth) →
          Execution.OracleInput (Native.Declared.model pair.modulus).classicalOracles
            (callerContext base pair.modulus) Reference)
        (_admitted : ∀ pair, admission base pair.modulus (inputs pair).localState),
        ENNReal.ofReal (1 - η) ≤
          (completedKeygenOutput base noQuantum bitWidth nonempty η inputs).toOuterMeasure
            {triple | ∃ factor, triple.2.2 = some factor ∧
              (factor = triple.1 ∨ factor = triple.2.1)}

/-- The one-time key exception and the calibrated repeated failure retain their source bound. -/
public lemma completedAsymptoticKeygenSuccess (η : Real)
    (etaPositive : 0 < η) : CompletedAsymptoticKeygenSuccess base noQuantum η := by
  filter_upwards [eventually_borrowedKeygen_success_ge_target base noQuantum η etaPositive]
    with bitWidth succeeds
  intro nonempty effective _reference inputs admitted
  exact succeeds nonempty effective inputs admitted

/-- The ordinary key-generation observable uses the same completed run. -/
public def keygenOutput (bitWidth : Nat)
    (nonempty : Nonempty (RSA.RSAKeyPairBits bitWidth))
    (η : Real) {Reference : Register}
    (inputs : (pair : RSA.RSAKeyPairBits bitWidth) →
      Execution.OracleInput (Native.Declared.model pair.modulus).classicalOracles
        (callerContext base pair.modulus) Reference) : PMF (Nat × Nat × Option Nat) :=
  completedKeygenOutput base noQuantum bitWidth nonempty η inputs

/-- Ordered keys are sampled once before executing the actual algorithm. -/
public lemma completedKeygenOutput_eq_algorithm (bitWidth : Nat)
    (nonempty : Nonempty (RSA.RSAKeyPairBits bitWidth))
    (η : Real) {Reference : Register}
    (inputs : (pair : RSA.RSAKeyPairBits bitWidth) →
      Execution.OracleInput (Native.Declared.model pair.modulus).classicalOracles
        (callerContext base pair.modulus) Reference) :
    completedKeygenOutput base noQuantum bitWidth nonempty η inputs =
      (RSA.RSAKeyGenBits bitWidth nonempty).bind fun pair =>
        ((algorithm base noQuantum pair.modulus η).run.outputDistribution
          (Native.Declared.sourceEnvironment (inputOfKeyPair pair)) (inputs pair)).map fun output =>
            (pair.p, pair.q, NativeRetrySelection.decodeFactor output) := by rfl

/-- The ordinary public average target refers to the same completed execution. -/
@[expose] public def AsymptoticKeygenSuccess (η : Real) : Prop :=
  CompletedAsymptoticKeygenSuccess base noQuantum η

/-- The public key average retains the original one-time exception bound. -/
public lemma asymptoticKeygenSuccess (η : Real)
    (etaPositive : 0 < η) : AsymptoticKeygenSuccess base noQuantum η :=
  completedAsymptoticKeygenSuccess base noQuantum η etaPositive

/-- Actual nonempty results meet the original calibrated conditional target. -/
public lemma completedAlgorithm_goodSuccess_ge_halfTarget {N : Nat}
    (good : Canonical.GoodKeyModel N) (η : Real)
    (etaPositive : 0 < η) {Reference : Register}
    (original : Execution.OracleInput
      (Native.Declared.model N).classicalOracles (callerContext base N) Reference)
    (admitted : NativeFiniteRetry.Calibration.retryCount η ≠ 0 →
      admission base N original.localState) :
    1 - ENNReal.ofReal (η / 2) ≤
      ((completedAlgorithm base noQuantum N η).run.outputDistribution
        (Native.Declared.sourceEnvironment good.input) original).toOuterMeasure
          {output | output ≠ CShape.Value.optionNone} := by
  have originalPrimes := borrowedRun_primeAcceptance_ge_halfTarget base noQuantum good η
    etaPositive original admitted
  rwa [borrowedRun_primeAcceptance_eq_populated base noQuantum good
    (NativeFiniteRetry.Calibration.retryCount η) original admitted] at originalPrimes

/-- The same actual output meets the conditional bound for the original declared primes. -/
public lemma algorithm_primeAcceptance_ge_halfTarget {N : Nat}
    (good : Canonical.GoodKeyModel N) (η : Real)
    (etaPositive : 0 < η) {Reference : Register}
    (original : Execution.OracleInput
      (Native.Declared.model N).classicalOracles (callerContext base N) Reference)
    (admitted : NativeFiniteRetry.Calibration.retryCount η ≠ 0 →
      admission base N original.localState) :
    1 - ENNReal.ofReal (η / 2) ≤
      ((algorithm base noQuantum N η).run.outputDistribution
        (Native.Declared.sourceEnvironment good.input) original).toOuterMeasure
          {output | NativeRetrySelection.decodeFactor output ∈ NativeBatchSuccess.accepts good} :=
  borrowedRun_primeAcceptance_ge_halfTarget base noQuantum good η etaPositive original admitted

/-- Depth for arbitrary event durations uses the actual completed native event allowance. -/
public lemma algorithm_wholeRunDepth_le {N : Nat} (input : Canonical.Input N)
    (η : Real) (duration : Resource.Event (Native.Declared.model N) → Nat)
    (path : (algorithm base noQuantum N η).run.code.Path) :
    (algorithm base noQuantum N η).run.code.depth duration path ≤
      ResourcePool.weightedCount duration
        (nativeEvents N (NativeFiniteRetry.Calibration.retryCount η)) :=
  Circuit.depth_le_weightedCount_of_pool_le (algorithm base noQuantum N η).run.code
    duration _ path (borrowedRun_pool_le base noQuantum N input
      (NativeFiniteRetry.Calibration.retryCount η) path)

/-- The number of retries times the larger paid batch also bounds arbitrary-duration depth. -/
public lemma algorithm_wholeRunDepth_le_batchMaximum {N : Nat} (input : Canonical.Input N)
    (η : Real) (duration : Resource.Event (Native.Declared.model N) → Nat)
    (path : (algorithm base noQuantum N η).run.code.Path) :
    (algorithm base noQuantum N η).run.code.depth duration path ≤
      NativeFiniteRetry.Calibration.retryCount η * maximumPaidBatchBudget N duration :=
  (algorithm_wholeRunDepth_le base noQuantum input η duration path).trans
    (nativeEvents_weightedCount_le_batches N _ duration)

/-- Every member and reset retains its original whole-run quantum-time allowance. -/
public lemma algorithm_wholeRunQuantumTime_le {N : Nat} (input : Canonical.Input N)
    (η : Real) (path : (algorithm base noQuantum N η).run.code.Path) :
    (algorithm base noQuantum N η).run.code.quantumTime path ≤
      16 * NativeFiniteRetry.Calibration.retryCount η *
          Native.Declared.memberQuantumTimeBound N +
        (17 * NativeFiniteRetry.Calibration.retryCount η - 1) *
          Native.Declared.resetQuantumTime N :=
  borrowedRun_quantumTime_le base noQuantum N input
    (NativeFiniteRetry.Calibration.retryCount η) path

/-- The same original whole-run quantum formula also covers zero on the total calibration. -/
public lemma problem_quantumTimeLimit {N : Nat} (η : Real) :
    (calibratedProblem base noQuantum N η).quantumTimeLimit =
      16 * NativeFiniteRetry.Calibration.retryCount η *
          Native.Declared.memberQuantumTimeBound N +
        (17 * NativeFiniteRetry.Calibration.retryCount η - 1) *
          Native.Declared.resetQuantumTime N := by
  unfold calibratedProblem
  rfl

private lemma fourierQuantumTime_mono {left right : Nat}
    (positive : 2 ≤ left) (ordered : left ≤ right) :
    Native.Declared.nativeFourierQuantumTimeBound left ≤
      Native.Declared.nativeFourierQuantumTimeBound right := by
  have leftNonzero : left / 2 ≠ 0 := by omega
  have rightNonzero : right / 2 ≠ 0 := by omega
  simp only [Native.Declared.nativeFourierQuantumTimeBound,
    ite_eq_right leftNonzero, ite_eq_right rightNonzero]
  exact Nat.add_le_add (Nat.add_le_add ordered
    (Nat.mul_le_mul_left 5 (Nat.choose_le_choose 2 ordered))) le_rfl

private lemma twice_choose_successor (width : Nat) :
    2 * (width + 1).choose 2 = width * (width + 1) := by
  induction width with
  | zero => norm_num
  | succ width previous =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      nlinarith

private lemma completeTime_polynomial (count width : Nat) :
    16 * count * (width + 6 + 5 * (width + 1).choose 2) + (17 * count - 1) =
      count * (40 * width ^ 2 + 56 * width + 113) - 1 := by
  have coefficient :
      16 * (width + 6 + 5 * (width + 1).choose 2) + 17 =
        40 * width ^ 2 + 56 * width + 113 := by
    have triangle := twice_choose_successor width
    nlinarith
  have joined :
      16 * count * (width + 6 + 5 * (width + 1).choose 2) + 17 * count =
        count * (40 * width ^ 2 + 56 * width + 113) := by
    rw [← coefficient]
    ring
  cases count with
  | zero => simp
  | succ count => omega

private lemma memberTime_closed (n : Nat) (large : 2 ≤ n) :
    2 + max (Native.Declared.nativeFourierQuantumTimeBound ((n + 2) / 2 + (n + 1)))
        (Native.Declared.nativeFourierQuantumTimeBound ((n + 2) / 2)) =
      n + (n + 2) / 2 + 6 + 5 * (n + (n + 2) / 2 + 1).choose 2 := by
  let tradeoff := (n + 2) / 2
  change 2 + max (Native.Declared.nativeFourierQuantumTimeBound (tradeoff + (n + 1)))
    (Native.Declared.nativeFourierQuantumTimeBound tradeoff) =
      n + tradeoff + 6 + 5 * (n + tradeoff + 1).choose 2
  have tradeoffLarge : 2 ≤ tradeoff := by
    dsimp [tradeoff]
    omega
  have joined : tradeoff + (n + 1) = n + tradeoff + 1 := by omega
  have ordered : tradeoff ≤ n + tradeoff + 1 := by omega
  have firstNonzero : (n + tradeoff + 1) / 2 ≠ 0 := by omega
  rw [joined, max_eq_left (fourierQuantumTime_mono tradeoffLarge ordered)]
  simp only [Native.Declared.nativeFourierQuantumTimeBound, ite_eq_right firstNonzero]
  omega

private lemma memberTime_sameBit {n : Nat} (pair : RSA.RSAKeyPairBits n)
    (large : 2 ≤ n) :
    Native.Declared.memberQuantumTimeBound pair.modulus =
      n + (n + 2) / 2 + 6 + 5 * (n + (n + 2) / 2 + 1).choose 2 := by
  have positive : 1 ≤ n := by omega
  unfold Native.Declared.memberQuantumTimeBound
  exact (congrArg₂ (fun short tradeoff =>
    2 + max (Native.Declared.nativeFourierQuantumTimeBound (tradeoff + short))
      (Native.Declared.nativeFourierQuantumTimeBound tradeoff))
    (shortLogBits_sameBit pair positive) (tradeoffBits_sameBit pair positive)).trans
      (memberTime_closed n large)

private lemma resetTime_sameBit {n : Nat} (pair : RSA.RSAKeyPairBits n) (large : 2 ≤ n) :
    Native.Declared.resetQuantumTime pair.modulus = 1 := by
  have positive : 1 ≤ n := by omega
  have nonzero : ShortDLP.totalQubits (Native.parameters pair.modulus) ≠ 0 := by
    rw [Native.nativeOracle_qubitCount_sameBit pair positive]
    omega
  exact ite_eq_right nonzero

private lemma completedTime_sameBit {n : Nat} (pair : RSA.RSAKeyPairBits n)
    (large : 2 ≤ n) (count : Nat) :
    completedQuantumTimeLimit pair.modulus count =
      count * (40 * (n + (n + 2) / 2) ^ 2 + 56 * (n + (n + 2) / 2) + 113) - 1 :=
  (congrArg₂ (fun member reset => 16 * count * member + (17 * count - 1) * reset)
    (memberTime_sameBit pair large) (resetTime_sameBit pair large)).trans (by
      simpa only [Nat.mul_one] using completeTime_polynomial count (n + (n + 2) / 2))

/-- The original independent whole-run bound in closed same-bit arithmetic. -/
public lemma problem_quantumTimeLimit_sameBit {n : Nat} (pair : RSA.RSAKeyPairBits n)
    (large : 2 ≤ n) (η : Real) :
    (calibratedProblem base noQuantum pair.modulus η).quantumTimeLimit =
      NativeFiniteRetry.Calibration.retryCount η *
        (40 * (n + (n + 2) / 2) ^ 2 + 56 * (n + (n + 2) / 2) + 113) - 1 := by
  change completedQuantumTimeLimit pair.modulus (NativeFiniteRetry.Calibration.retryCount η) = _
  exact completedTime_sameBit pair large _

/-- Every actual path of the same public algorithm obeys the closed same-bit time bound. -/
public lemma algorithm_wholeRunQuantumTime_sameBit_le {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (large : 2 ≤ n) (input : Canonical.Input pair.modulus)
    (η : Real) (path : (algorithm base noQuantum pair.modulus η).run.code.Path) :
    (algorithm base noQuantum pair.modulus η).run.code.quantumTime path ≤
      NativeFiniteRetry.Calibration.retryCount η *
        (40 * (n + (n + 2) / 2) ^ 2 + 56 * (n + (n + 2) / 2) + 113) - 1 := by
  have bound := borrowedRun_quantumTime_le base noQuantum pair.modulus input
    (NativeFiniteRetry.Calibration.retryCount η) path
  exact bound.trans_eq (completedTime_sameBit pair large _)

private lemma storedRun_output_listing (N count : Nat) :
    (storedRun base noQuantum N count).output.listing =
      (Finite.context (callerContext base N) (callerContext_empty base noQuantum N) N count).keys :=
  by
    unfold storedRun
    cases count with
    | zero => rfl
    | succ laterCount =>
      exact completedPositiveRun_output_listing (borrowedContext base N)
        (borrowedContext_empty base noQuantum N) N (borrowedModulus base N) laterCount

/-- The ordinary completed run exposes every available caller and completed-output key. -/
public lemma algorithm_output_listing (N : Nat) (η : Real) :
    (algorithm base noQuantum N η).run.output.listing =
      (Finite.context (callerContext base N) (callerContext_empty base noQuantum N) N
        (NativeFiniteRetry.Calibration.retryCount η)).keys :=
  storedRun_output_listing base noQuantum N (NativeFiniteRetry.Calibration.retryCount η)

/-- The ordinary public completed algorithm retains the original single-bank
same-bit qubit width on every actual path. -/
public lemma algorithm_resident_qubits_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (etaPositive : 0 < η) (etaLessOne : η < 1)
    (path : (algorithm base noQuantum pair.modulus η).run.code.Path) :
    (algorithm base noQuantum pair.modulus η).run.code.peakResidentSpace path
      (.quantumSystems 2) ≤ 3 * n + 2 * ((n + 2) / 2) + 1 := by
  have bounded := borrowedRun_resident_le
    base noQuantum pair.modulus input (NativeFiniteRetry.Calibration.retryCount η) path
  have qubits :
    Finite.Cleanup.qubitBound pair.modulus (NativeFiniteRetry.Calibration.retryCount η) =
      3 * n + 2 * ((n + 2) / 2) + 1 := by
    have countPositive :=
      NativeFiniteRetry.Calibration.realRetryCount_pos η etaPositive etaLessOne
    obtain ⟨count, countEq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt countPositive)
    change Finite.Cleanup.qubitBound pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η) = _
    rw [countEq]
    exact Finite.Cleanup.declaredCleanup_qubitBound_sameBit pair positive count
  have caller : (callerContext base pair.modulus).residentSpace (.quantumSystems 2) = 0 := by
    rw [RuntimeCtx.residentSpace_quantumSystems, RuntimeCtx.quantumLayout, dimensionCount_ofWires]
    simp only [callerContext_empty base noQuantum pair.modulus, List.map_nil, List.count_nil]
  have quantumSpace :
      Finite.additionalSpace pair.modulus (NativeFiniteRetry.Calibration.retryCount η)
        (.quantumSystems 2) =
        Finite.Cleanup.qubitBound pair.modulus (NativeFiniteRetry.Calibration.retryCount η) := by
    simpa using Finite.Cleanup.declaredCleanup_additionalSpace_quantum
      pair.modulus (NativeFiniteRetry.Calibration.retryCount η) 2
  have allowance :
      (Finite.additionalSpace pair.modulus (NativeFiniteRetry.Calibration.retryCount η) +
        (callerContext base pair.modulus).residentSpace) (.quantumSystems 2) =
          Finite.Cleanup.qubitBound pair.modulus (NativeFiniteRetry.Calibration.retryCount η) +
            (callerContext base pair.modulus).residentSpace (.quantumSystems 2) :=
    congrArg (· + (callerContext base pair.modulus).residentSpace (.quantumSystems 2))
      quantumSpace
  exact (bounded (.quantumSystems 2)).trans_eq
    (allowance.trans (by rw [qubits, caller, Nat.add_zero]))

/-- The resident classical count includes the actual borrowed modulus word. -/
public lemma problem_resident_classicalBits {N : Nat} (η : Real) :
    (calibratedProblem base noQuantum N η).resources.resident .classicalBits =
      Finite.Cleanup.classicalBitBound N (NativeFiniteRetry.Calibration.retryCount η) +
        ((Nat.clog 2 (N + 1) + 1) + base.residentSpace .classicalBits) := by
  change (Finite.additionalSpace N _ + (callerContext base N).residentSpace) .classicalBits = _
  rw [Pi.add_apply, Finite.Cleanup.declaredCleanup_additionalSpace_classicalBits]
  rw [callerContext, borrowedContext, RuntimeCtx.residentSpace_addBorrowedInput]
  simp [SpacePool.ofShape, CShape.bitWidth, arithmeticBits]

/-- Each actual run fits the complete resident allowance, including the borrowed word. -/
public lemma algorithm_resident_classicalBits_le {N : Nat}
    (input : Canonical.Input N) (η : Real)
    (path : (algorithm base noQuantum N η).run.code.Path) :
    (algorithm base noQuantum N η).run.code.peakResidentSpace path .classicalBits ≤
      Finite.Cleanup.classicalBitBound N (NativeFiniteRetry.Calibration.retryCount η) +
        ((Nat.clog 2 (N + 1) + 1) + base.residentSpace .classicalBits) := by
  rw [← problem_resident_classicalBits base noQuantum η]
  exact borrowedRun_resident_le base noQuantum N input
    (NativeFiniteRetry.Calibration.retryCount η) path .classicalBits

/-- Whole-run resident bits on any same-bit path, including the borrowed modulus. -/
public lemma algorithm_resident_classicalBits_sameBit_le {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n) (input : Canonical.Input pair.modulus)
    (η : Real) (path : (algorithm base noQuantum pair.modulus η).run.code.Path) :
    (algorithm base noQuantum pair.modulus η).run.code.peakResidentSpace path .classicalBits ≤
      880803934 * n + 293601328 * ((n + 2) / 2) + 587202961 +
        base.residentSpace .classicalBits := by
  refine (algorithm_resident_classicalBits_le base noQuantum input η path).trans ?_
  rw [← Nat.add_assoc, classicalBitBound_with_input_sameBit pair positive]
  split <;> omega

/-- The borrowed word contributes no auxiliary classical bits. -/
public lemma problem_auxiliary_classicalBits {N : Nat} (η : Real) :
    (calibratedProblem base noQuantum N η).resources.auxiliary .classicalBits =
      Finite.Cleanup.classicalBitBound N (NativeFiniteRetry.Calibration.retryCount η) +
        base.auxiliarySpace .classicalBits := by
  change (Finite.additionalSpace N _ + (callerContext base N).auxiliarySpace) .classicalBits = _
  rw [callerContext, borrowedContext, RuntimeCtx.auxiliarySpace_addBorrowedInput, Pi.add_apply,
    Finite.Cleanup.declaredCleanup_additionalSpace_classicalBits]

/-- The actual model adds only its original qubit bank on every quantum dimension. -/
public lemma problem_resident_quantumSystems {N : Nat} (η : Real) (dimension : ℕ+) :
    (calibratedProblem base noQuantum N η).resources.resident (.quantumSystems dimension) =
      (if (2 : ℕ+) = dimension then
        Finite.Cleanup.qubitBound N (NativeFiniteRetry.Calibration.retryCount η) else 0) +
          base.residentSpace (.quantumSystems dimension) := by
  change (Finite.additionalSpace N _ + (callerContext base N).residentSpace)
    (.quantumSystems dimension) = _
  rw [callerContext, borrowedContext, RuntimeCtx.residentSpace_addBorrowedInput, Pi.add_apply,
    Finite.Cleanup.declaredCleanup_additionalSpace_quantum]
  simp [SpacePool.ofShape]

/-- The original qubit width is also the complete auxiliary allowance. -/
public lemma problem_auxiliary_quantumSystems {N : Nat} (η : Real) (dimension : ℕ+) :
    (calibratedProblem base noQuantum N η).resources.auxiliary (.quantumSystems dimension) =
      (if (2 : ℕ+) = dimension then
        Finite.Cleanup.qubitBound N (NativeFiniteRetry.Calibration.retryCount η) else 0) +
          base.auxiliarySpace (.quantumSystems dimension) := by
  change (Finite.additionalSpace N _ + (callerContext base N).auxiliarySpace)
    (.quantumSystems dimension) = _
  rw [callerContext, borrowedContext, RuntimeCtx.auxiliarySpace_addBorrowedInput, Pi.add_apply,
    Finite.Cleanup.declaredCleanup_additionalSpace_quantum]

end

end QuantumAlg.Factoring.EkeraHastadStyle
