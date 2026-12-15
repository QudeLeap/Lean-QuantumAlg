/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Calibration
public import QuantumAlg.Core.Base.Accounting.OracleWeight
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Interface
public import QuantumAlg.Util.RSA.KeyGeneration
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Interface
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.ClassicalAllowance
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.Counts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint.GateCounts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.GateCounts
import all QuantumAlg.Core.Base.Accounting.OracleWeight
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage.Macros
import QuantumAlg.Util.Nat.ChooseTwo

/-!
# Public resource observations of the completed original-width EH candidate

Native query occurrences, actual source-construction macro statistics and
literal classical-instruction ceilings all observe the same canonical run.
Macro statistics retain their expanded one-qubit/CNOT meaning and are never
presented as additional native coordinates.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle

open Canonical Canonical.OracleModel Native.Declared.Retry
open Native.Declared.StoredOperands

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

private abbrev declaredQueryEvent (N : Nat) :
    Resource.Event (Native.Declared.model N) :=
  .oracle .groupOperation

private lemma oracleWeight_eq_group_indicator (N : Nat)
    (event : Resource.Event (Native.Declared.model N)) :
    Resource.Event.oracleWeight event =
      if event = declaredQueryEvent N then 1 else 0 := by
  cases event with
  | classicalOperation _ => simp [Resource.Event.oracleWeight, declaredQueryEvent]
  | classicalQuery _ => simp [Resource.Event.oracleWeight, declaredQueryEvent]
  | gate _ => simp [Resource.Event.oracleWeight, declaredQueryEvent]
  | oracle coordinate =>
      change ShortDLP.DeclaredCoordinate at coordinate
      cases coordinate
      simp [Resource.Event.oracleWeight, declaredQueryEvent]
  | preparation _ => simp [Resource.Event.oracleWeight, declaredQueryEvent]
  | measurement _ => simp [Resource.Event.oracleWeight, declaredQueryEvent]

private lemma oracleCount_eq_groupQuery (N : Nat)
    (pool : ResourcePool (Native.Declared.model N)) :
    ResourcePool.weightedCount Resource.Event.oracleWeight pool =
      ResourcePool.count (declaredQueryEvent N) pool :=
  ResourcePool.weightedCount_eq_count_of_indicator _ _
    (oracleWeight_eq_group_indicator N) pool

/-- Exact granted-query count of the canonical completed-batch candidate,
including its classical zero-count branch and every paid reset. -/
public lemma completedAlgorithm_query_count {N : Nat} (input : Canonical.Input N)
    (count : Nat)
    (path : (storedRun base noQuantum N count).code.Path) :
    ResourcePool.weightedCount Resource.Event.oracleWeight
      ((storedRun base noQuantum N count).code.resourcePool path) =
        16 * count := by
  rw [oracleCount_eq_groupQuery N]
  exact borrowedRun_query_count base noQuantum N input count path

/-- Source-construction statistics for the actual completed candidate. -/
public def completedAlgorithmSourceMacroCount {N : Nat} (_input : Canonical.Input N)
    (count : Nat) (name : String)
    (path : (storedRun base noQuantum N count).code.Path) : Nat :=
  ResourcePool.weightedCount Resource.Event.oracleWeight
    ((storedRun base noQuantum N count).code.resourcePool path) *
      ShortDLP.DeclaredStage.sourceMacroCount N (Native.parameters N) name

/-- Actual completed paths retain the source Hadamard preparation and the two
inverse-QFT Hadamard layers at every one of their sixteen queries per batch. -/
public lemma completedAlgorithm_hadamard_count {N : Nat}
    (input : Canonical.Input N) (count : Nat)
    (path : (storedRun base noQuantum N count).code.Path) :
    completedAlgorithmSourceMacroCount base noQuantum input count "hadamard" path =
      32 * count *
        ((Native.parameters N).ell + (Native.parameters N).m +
          (Native.parameters N).ell) := by
  rw [completedAlgorithmSourceMacroCount,
    completedAlgorithm_query_count base noQuantum input count path,
    ShortDLP.DeclaredStage.declaredStage_sourceMacroCount]
  simp [ShortDLP.firstBits]
  ring

/-- The actual completed path repeats the original controlled-phase source
construction once per declared member. -/
public lemma completedAlgorithm_controlledPhase_count {N : Nat}
    (input : Canonical.Input N) (count : Nat)
    (path : (storedRun base noQuantum N count).code.Path) :
    completedAlgorithmSourceMacroCount base noQuantum input count
      "controlled-phase" path =
        16 * count *
          (((Native.parameters N).ell + (Native.parameters N).m).choose 2 +
            (Native.parameters N).ell.choose 2) := by
  rw [completedAlgorithmSourceMacroCount,
    completedAlgorithm_query_count base noQuantum input count path,
    ShortDLP.DeclaredStage.declaredStage_sourceMacroCount]
  simp [ShortDLP.firstBits]

/-- The same actual completed members retain the two inverse-QFT reversal
constructions on each of their original-width paths. -/
public lemma completedAlgorithm_swap_count {N : Nat}
    (input : Canonical.Input N) (count : Nat)
    (path : (storedRun base noQuantum N count).code.Path) :
    completedAlgorithmSourceMacroCount base noQuantum input count "swap" path =
      16 * count *
        (((Native.parameters N).ell + (Native.parameters N).m) / 2 +
          (Native.parameters N).ell / 2) := by
  rw [completedAlgorithmSourceMacroCount,
    completedAlgorithm_query_count base noQuantum input count path,
    ShortDLP.DeclaredStage.declaredStage_sourceMacroCount]
  simp [ShortDLP.firstBits]

private lemma completedWidths_sameBit {n : Nat} (pair : RSA.RSAKeyPairBits n)
    (positive : 1 ≤ n) :
    (Native.parameters pair.modulus).ell + (Native.parameters pair.modulus).m =
        n + 1 + (n + 2) / 2 ∧
      (Native.parameters pair.modulus).ell = (n + 2) / 2 := by
  constructor
  · simp only [Native.parameters, shortLogBits_sameBit pair positive,
      tradeoffBits_sameBit pair positive, RSA.GeneratorOrder.m,
      RSA.GeneratorOrder.ell]
    omega
  · simp only [Native.parameters, tradeoffBits_sameBit pair positive,
      RSA.GeneratorOrder.ell]

/-- The completed candidate retains the original same-bit Hadamard source
formula on every actual path, including all sixteen observations per batch. -/
public lemma completedAlgorithm_hadamard_count_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (count : Nat)
    (path : (storedRun base noQuantum pair.modulus count).code.Path) :
    completedAlgorithmSourceMacroCount base noQuantum input count "hadamard" path =
      32 * count * (n + 1 + 2 * ((n + 2) / 2)) := by
  rw [completedAlgorithm_hadamard_count]
  obtain ⟨first, ell⟩ := completedWidths_sameBit pair positive
  rw [ell] at first
  rw [ell, first]
  ring

/-- Both completed inverse-QFT constructions retain the original same-bit
controlled-phase source statistic. -/
public lemma completedAlgorithm_controlledPhase_count_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (count : Nat)
    (path : (storedRun base noQuantum pair.modulus count).code.Path) :
    completedAlgorithmSourceMacroCount base noQuantum input count
      "controlled-phase" path =
        8 * count *
          ((n + 1 + (n + 2) / 2) * (n + 1 + (n + 2) / 2 - 1) +
            ((n + 2) / 2) * ((n + 2) / 2 - 1)) := by
  rw [completedAlgorithm_controlledPhase_count]
  obtain ⟨first, ell⟩ := completedWidths_sameBit pair positive
  rw [first, ell]
  exact QuantumAlg.ChooseTwo.weighted_choose_two_sum count _ _

/-- The completed candidate's actual same-bit SWAP source count equals the
preserved sixteen-member formula at every requested batch count. -/
public lemma completedAlgorithm_swap_count_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (count : Nat)
    (path : (storedRun base noQuantum pair.modulus count).code.Path) :
    completedAlgorithmSourceMacroCount base noQuantum input count "swap" path =
      16 * count *
        ((n + 1 + (n + 2) / 2) / 2 + ((n + 2) / 2) / 2) := by
  rw [completedAlgorithm_swap_count]
  obtain ⟨first, ell⟩ := completedWidths_sameBit pair positive
  rw [first, ell]

/-- An independent literal-classical allowance for the actual completed
schedule. Every later batch includes its own selected-result pack and reset. -/
public def completedClassicalOperationBudget (N count : Nat) : Nat :=
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight
    (completedEventBudget N count)

/-- Each actual path respects the independent native allowance, including zero batches. -/
public lemma completedAlgorithm_classicalOperation_le_budget {N : Nat}
    (input : Canonical.Input N) (count : Nat)
    (path : (storedRun base noQuantum N count).code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((storedRun base noQuantum N count).code.resourcePool path) ≤
        completedClassicalOperationBudget N count :=
  ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight
    (borrowedRun_pool_le base noQuantum N input count path)

/-- Every actual same-bit path pays all classical operations within the original linear cap. -/
public lemma completedAlgorithm_classicalOperation_sameBit_le_linear {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (count : Nat)
    (path : (storedRun base noQuantum pair.modulus count).code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((storedRun base noQuantum pair.modulus count).code.resourcePool path) ≤
        count * (2 ^ 52 * n + 1) :=
  borrowedRun_classical_sameBit_le_linear base noQuantum pair positive input count path

/-- Every actual same-bit path pays all classical operations within the original cubic cap. -/
public lemma completedAlgorithm_classicalOperation_sameBit_le_cubic {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (count : Nat)
    (path : (storedRun base noQuantum pair.modulus count).code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((storedRun base noQuantum pair.modulus count).code.resourcePool path) ≤
        2 ^ 54 * count * n ^ 3 + 2 :=
  borrowedRun_classical_sameBit_le_cubic base noQuantum pair positive input count path

/-- Source-construction counts of the ordinary named public algorithm. -/
public def algorithmSourceMacroCount {N : Nat} (_input : Canonical.Input N)
    (η : Real) (name : String)
    (path : (storedRun base noQuantum N
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) : Nat :=
  completedAlgorithmSourceMacroCount base noQuantum _input
    (NativeFiniteRetry.Calibration.retryCount η) name path

/-- The named public algorithm makes exactly sixteen group queries per
calibrated completed batch, including every paid intermediate cleanup. -/
public lemma algorithm_query_count {N : Nat} (input : Canonical.Input N)
    (η : Real)
    (path : (storedRun base noQuantum N
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.weightedCount Resource.Event.oracleWeight
      ((storedRun base noQuantum N
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) =
        16 * NativeFiniteRetry.Calibration.retryCount η :=
  completedAlgorithm_query_count base noQuantum input
    (NativeFiniteRetry.Calibration.retryCount η) path

/-- The named completed run has no peripheral Toffoli event on any actual
path. Its declared group-operation oracle is a separate query coordinate. -/
public lemma algorithm_toffoli_count {N : Nat} (input : Canonical.Input N)
    (η : Real)
    (path : (storedRun base noQuantum N
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.count (model := Native.Declared.model N)
      (.gate AlgorithmGate.Coordinate.toffoli)
      ((storedRun base noQuantum N
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) = 0 :=
  borrowedRun_toffoli_count base noQuantum N input
    (NativeFiniteRetry.Calibration.retryCount η) path

/-- The named completed run's actual CNOT count is bounded by the expanded
controlled-phase and SWAP constructions in its sixteen members per batch. -/
public lemma algorithm_cnot_count_le {N : Nat} (input : Canonical.Input N)
    (η : Real)
    (_etaPositive : 0 < η) (_etaLessOne : η < 1)
    (path : (storedRun base noQuantum N
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.count (model := Native.Declared.model N)
      (.gate AlgorithmGate.Coordinate.cnot)
      ((storedRun base noQuantum N
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) ≤
      2 * algorithmSourceMacroCount base noQuantum input η
        "controlled-phase" path +
      3 * algorithmSourceMacroCount base noQuantum input η "swap" path := by
  have bounded := borrowedRun_gate_count_le base noQuantum N input
    (NativeFiniteRetry.Calibration.retryCount η) .cnot path
  simp only [gateEvent, Native.Declared.member_cnot_count, Native.Declared.reset_gate_count,
    reduceCtorEq, ite_false, Nat.mul_zero, Nat.add_zero] at bounded
  have macros :
      2 * algorithmSourceMacroCount base noQuantum input η
          "controlled-phase" path +
        3 * algorithmSourceMacroCount base noQuantum input η "swap" path =
      16 * NativeFiniteRetry.Calibration.retryCount η *
        (2 * ShortDLP.DeclaredStage.sourceMacroCount
          N (Native.parameters N) "controlled-phase" +
         3 * ShortDLP.DeclaredStage.sourceMacroCount
           N (Native.parameters N) "swap") := by
    simp only [algorithmSourceMacroCount, completedAlgorithmSourceMacroCount]
    rw [algorithm_query_count base noQuantum input η path]
    ring
  rw [macros]
  exact bounded

private lemma resetCount_eq (count : Nat) (positive : 0 < count) :
    17 * count - 1 = 16 + 17 * count.pred := by
  obtain ⟨laterCount, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  rw [Nat.pred_succ]
  omega

/-- The named completed run's actual one-qubit gates include the expanded
member constructions and every reserved physical-reset correction. -/
public lemma algorithm_singleQubit_count_le {N : Nat} (input : Canonical.Input N)
    (η : Real)
    (etaPositive : 0 < η) (etaLessOne : η < 1)
    (path : (storedRun base noQuantum N
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.count (model := Native.Declared.model N)
      (.gate AlgorithmGate.Coordinate.singleQubit)
      ((storedRun base noQuantum N
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) ≤
      algorithmSourceMacroCount base noQuantum input η "hadamard" path +
        3 * algorithmSourceMacroCount base noQuantum input η
          "controlled-phase" path +
        (16 + 17 * Nat.pred (NativeFiniteRetry.Calibration.retryCount η)) *
          ((Native.parameters N).ell + (Native.parameters N).m +
            (Native.parameters N).ell + (Native.parameters N).workspaceBits) := by
  have bounded := borrowedRun_gate_count_le base noQuantum N input
    (NativeFiniteRetry.Calibration.retryCount η) .singleQubit path
  have positive := NativeFiniteRetry.Calibration.realRetryCount_pos η etaPositive etaLessOne
  have resets := resetCount_eq (NativeFiniteRetry.Calibration.retryCount η) positive
  simp only [gateEvent, Native.Declared.member_singleQubit_count,
    Native.Declared.reset_gate_count, ↓reduceIte, Nat.mul_one, resets, ShortDLP.totalQubits,
    ShortDLP.firstBits] at bounded
  have macros :
      algorithmSourceMacroCount base noQuantum input η "hadamard" path +
        3 * algorithmSourceMacroCount base noQuantum input η
          "controlled-phase" path =
      16 * NativeFiniteRetry.Calibration.retryCount η *
        (ShortDLP.DeclaredStage.sourceMacroCount N (Native.parameters N) "hadamard" +
         3 * ShortDLP.DeclaredStage.sourceMacroCount
           N (Native.parameters N) "controlled-phase") := by
    simp only [algorithmSourceMacroCount, completedAlgorithmSourceMacroCount]
    rw [algorithm_query_count base noQuantum input η path]
    ring
  rw [macros]
  exact bounded

/-- The named public algorithm's actual Hadamard source-construction count. -/
public lemma algorithm_hadamard_count_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (path : (storedRun base noQuantum pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    algorithmSourceMacroCount base noQuantum input η "hadamard" path =
      32 * NativeFiniteRetry.Calibration.retryCount η *
        (n + 1 + 2 * ((n + 2) / 2)) :=
  completedAlgorithm_hadamard_count_sameBit base noQuantum pair positive input
    (NativeFiniteRetry.Calibration.retryCount η) path

/-- Both actual inverse QFTs retain the same-bit controlled-phase statistic
on the named public completed algorithm. -/
public lemma algorithm_controlledPhase_count_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (path : (storedRun base noQuantum pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    algorithmSourceMacroCount base noQuantum input η "controlled-phase" path =
      8 * NativeFiniteRetry.Calibration.retryCount η *
        ((n + 1 + (n + 2) / 2) * (n + 1 + (n + 2) / 2 - 1) +
          ((n + 2) / 2) * ((n + 2) / 2 - 1)) :=
  completedAlgorithm_controlledPhase_count_sameBit
    base noQuantum pair positive input (NativeFiniteRetry.Calibration.retryCount η) path

/-- Both inverse-QFT reversals retain the same-bit SWAP statistic on the
named public completed algorithm. -/
public lemma algorithm_swap_count_sameBit {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (path : (storedRun base noQuantum pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    algorithmSourceMacroCount base noQuantum input η "swap" path =
      16 * NativeFiniteRetry.Calibration.retryCount η *
        ((n + 1 + (n + 2) / 2) / 2 + ((n + 2) / 2) / 2) :=
  completedAlgorithm_swap_count_sameBit
    base noQuantum pair positive input (NativeFiniteRetry.Calibration.retryCount η) path

/-- The actual CNOT coordinate has a closed same-bit bound on the named
completed run; both inverse QFTs and their SWAP reversals are included. -/
public lemma algorithm_cnot_count_sameBit_le {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (etaPositive : 0 < η) (etaLessOne : η < 1)
    (path : (storedRun base noQuantum pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.count (model := Native.Declared.model pair.modulus)
      (.gate AlgorithmGate.Coordinate.cnot)
      ((storedRun base noQuantum pair.modulus
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) ≤
      2 * (8 * NativeFiniteRetry.Calibration.retryCount η *
        ((n + 1 + (n + 2) / 2) * (n + 1 + (n + 2) / 2 - 1) +
          ((n + 2) / 2) * ((n + 2) / 2 - 1))) +
      3 * (16 * NativeFiniteRetry.Calibration.retryCount η *
        ((n + 1 + (n + 2) / 2) / 2 + ((n + 2) / 2) / 2)) := by
  simpa only [algorithm_controlledPhase_count_sameBit base noQuantum pair
      positive input η path,
    algorithm_swap_count_sameBit base noQuantum pair positive input η path] using
    algorithm_cnot_count_le base noQuantum input η etaPositive etaLessOne path

/-- The actual one-qubit coordinate has a closed same-bit bound, charging
the corrections of all completed physical resets. -/
public lemma algorithm_singleQubit_count_sameBit_le {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (etaPositive : 0 < η) (etaLessOne : η < 1)
    (path : (storedRun base noQuantum pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.count (model := Native.Declared.model pair.modulus)
      (.gate AlgorithmGate.Coordinate.singleQubit)
      ((storedRun base noQuantum pair.modulus
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) ≤
      32 * NativeFiniteRetry.Calibration.retryCount η *
        (n + 1 + 2 * ((n + 2) / 2)) +
      3 * (8 * NativeFiniteRetry.Calibration.retryCount η *
        ((n + 1 + (n + 2) / 2) * (n + 1 + (n + 2) / 2 - 1) +
          ((n + 2) / 2) * ((n + 2) / 2 - 1))) +
      (16 + 17 * Nat.pred (NativeFiniteRetry.Calibration.retryCount η)) *
        (3 * n + 2 * ((n + 2) / 2) + 1) := by
  have width :
      (Native.parameters pair.modulus).ell + (Native.parameters pair.modulus).m +
        (Native.parameters pair.modulus).ell +
          (Native.parameters pair.modulus).workspaceBits =
        3 * n + 2 * ((n + 2) / 2) + 1 := by
    simpa only [ShortDLP.totalQubits, ShortDLP.firstBits] using
      Native.nativeOracle_qubitCount_sameBit pair positive
  simpa only [algorithm_hadamard_count_sameBit base noQuantum pair
      positive input η path,
    algorithm_controlledPhase_count_sameBit base noQuantum pair
      positive input η path, width] using
    algorithm_singleQubit_count_le base noQuantum input η etaPositive etaLessOne path

/-- The named public completed algorithm pays every classical operation,
including the extra result packs, within the original same-bit cubic reserve. -/
public lemma algorithm_classicalOperation_sameBit_le_cubic {n : Nat}
    (pair : RSA.RSAKeyPairBits n) (positive : 1 ≤ n)
    (input : Canonical.Input pair.modulus) (η : Real)
    (path : (storedRun base noQuantum pair.modulus
      (NativeFiniteRetry.Calibration.retryCount η)).code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((storedRun base noQuantum pair.modulus
        (NativeFiniteRetry.Calibration.retryCount η)).code.resourcePool path) ≤
        2 ^ 54 * NativeFiniteRetry.Calibration.retryCount η * n ^ 3 + 2 :=
  completedAlgorithm_classicalOperation_sameBit_le_cubic
    base noQuantum pair positive input (NativeFiniteRetry.Calibration.retryCount η) path

end

end QuantumAlg.Factoring.EkeraHastadStyle
