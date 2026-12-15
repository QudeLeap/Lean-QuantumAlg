/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.RSA.Results
public import QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds.Gates
public import QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds.Classical
import all QuantumAlg.Algorithms.Factoring.RSA
import all QuantumAlg.Algorithms.Factoring.RSA.Results
import all QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds
import all QuantumAlg.Algorithms.Factoring.RSA.ScalarBounds.Gates
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Endpoint
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Ledger
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Events
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Space
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Literal.Time
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.AllPath.ClassicalLedger
import all QuantumAlg.Algorithms.Factoring.RSA2048.Measured.Runtime.GateBudget
import all QuantumAlg.Core.Base.Accounting.Weighted.Cardinality

/-!
# RSA scalar allowances for arbitrary classical callers

Both contracts use the stored modulus as an actual borrowed input. The
resource observations include its resident space. The independent event
ledger bounds supported runs. Unrestricted paths have separate limits.
-/

namespace QuantumAlg.Factoring.RSA

open Execution EkeraHastadStyle.Canonical Measured.Runtime

noncomputable section

variable [configuration : Configuration]

/-- The calibrated contract over a classical caller extended by one borrowed modulus. -/
public def problemWithCaller (base : RuntimeCtx .quantum) (quiet : base.quantumWires = [])
    (N : Nat) (η : Real) :
    Problem (.quantum AlgorithmGate.model .empty BitWord.model .empty) (callerWithBase base N)
      (outputContext (callerWithBase base N) (callerWithBase_noQuantum base quiet N) N
        (NativeFiniteRetry.Calibration.retryCount η)) (LatticeBatchRecoveryOutput.OutputShape N) :=
  storedRealProblem base quiet N η

/-- The same finite-count program solves the calibrated borrowed-modulus contract. -/
public lemma algorithmWithCaller_solves (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N : Nat) (η : Real) (positive : 0 < η) (small : η < 1) :
    (algorithmWithCallerAtCount base quiet N (NativeFiniteRetry.Calibration.retryCount η)).Solves
      (problemWithCaller base quiet N η) :=
  storedRealAlgorithm_solves base quiet N η positive small

namespace ScalarBounds

/-- Both space roles, each native gate coordinate, quantum time and classical work. -/
@[expose] public def Coordinates (N count : Nat) {pre post : RuntimeCtx .quantum}
    {shape : CShape}
    (p : Problem (.quantum AlgorithmGate.model .empty BitWord.model .empty) pre post shape) :
    Prop :=
  p.resources.resident .classicalBits =
      pre.residentSpace .classicalBits + classicalSpaceEnvelope N count ∧
  p.resources.auxiliary .classicalBits =
      pre.auxiliarySpace .classicalBits + classicalSpaceEnvelope N count ∧
  p.resources.resident (.quantumSystems 2) =
      pre.residentSpace (.quantumSystems 2) + qubitEnvelope N ∧
  p.resources.auxiliary (.quantumSystems 2) =
      pre.auxiliarySpace (.quantumSystems 2) + qubitEnvelope N ∧
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate .toffoli) p.resources.events = toffoliEnvelope N count ∧
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate .cnot) p.resources.events = cnotEnvelope N count ∧
  ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model .empty)
    (.gate .singleQubit) p.resources.events ≤ singleQubitEnvelope N count ∧
  p.quantumTimeLimit ≤ quantumTimeEnvelope N count ∧
  ResourcePool.weightedCount Resource.Event.classicalOperationWeight p.resources.events ≤
    classicalOperationEnvelope N count

private lemma ledger_gate (N later : Nat) (width : 0 < arithmeticBits N)
    (gate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := Model) (.gate gate) (runEventBudget N (later + 1)) =
      gateCountBoundAtCount N (later + 1) gate := by
  rw [runEventBudget, ResourcePool.count_add, runClassicalBudget_eq_literal N _ width,
    literal_paid_gate_count, Nat.zero_add, gateCountBoundAtCount, ite_eq_right (Nat.succ_ne_zero _)]

open RSA2048.Measured.Runtime in
omit configuration in
private lemma quantum_only (t c h m p : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (ResourcePool.ofCounts (namedCoordinates t c h m p)) = 0 := by
  simp [namedCoordinates, toffoliEvent, cnotEvent, singleQubitEvent, measurementEvent,
    preparationEvent, ResourcePool.ofCounts, Resource.Event.classicalOperationWeight]

private lemma ledger_classical (N later : Nat) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (runEventBudget N (later + 1)) ≤ classicalOperationBoundAtCount N (later + 1) := by
  have zero : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (positiveQuantumBudget N (later + 1)) = 0 := by
    rw [RSA2048.Measured.Runtime.positiveQuantumBudget_eq_literal]
    exact quantum_only _ _ _ _ _
  rw [runEventBudget, ResourcePool.weightedCount_add, zero, Nat.add_zero]
  exact ResourcePool.classical_weight_le_card _

private lemma space_axes (N later : Nat) (key : GoodKeyModel N) :
    runtimeSpaceLimit N (later + 1) .classicalBits = classicalSpaceEnvelope N (later + 1) ∧
    runtimeSpaceLimit N (later + 1) (.quantumSystems 2) = qubitEnvelope N := by
  rcases key with ⟨b, pair, rfl, effective, _⟩
  have lower : 512 ≤ b := effective
  refine ⟨sameBit_classicalSpaceEnvelope_eq pair (by omega) later, ?_⟩
  rw [added_quantum_projection, ite_eq_left rfl, literalQubits,
    ite_eq_right (Nat.succ_ne_zero later), qubitEnvelope]

private lemma classical_cost (N later : Nat) (key : GoodKeyModel N) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      (runEventBudget N (later + 1)) ≤ classicalOperationEnvelope N (later + 1) := by
  rcases key with ⟨b, pair, rfl, effective, _⟩
  have lower : 512 ≤ b := effective
  exact (ledger_classical pair.modulus later).trans
    (sameBit_classicalOperationEnvelope_le pair (by omega) later)

private lemma coordinates_of_ledger {N count : Nat} (key : GoodKeyModel N)
    (positive : 0 < count) {pre post : RuntimeCtx .quantum} {shape : CShape}
    (p : Problem Model pre post shape)
    (resident : p.resources.resident = pre.residentSpace + runtimeSpaceLimit N count)
    (auxiliary : p.resources.auxiliary = pre.auxiliarySpace + runtimeSpaceLimit N count)
    (events : p.resources.events = runEventBudget N count)
    (time : p.quantumTimeLimit = quantumTimeBoundAtCount N count) :
    Coordinates N count p := by
  obtain ⟨later, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨bits, bank⟩ := space_axes N later key
  have gates := ledger_gate N later ((by decide : 0 < 5).trans_le (key_wide N key))
  unfold Coordinates
  rw [resident, auxiliary, events, time]
  simp only [Pi.add_apply, bits, bank, true_and]
  exact ⟨(gates .toffoli).trans (toffoliEnvelope_eq N later),
    (gates .cnot).trans (cnotEnvelope_eq N later),
    (gates .singleQubit).trans_le (singleQubitEnvelope_le N later),
    quantumTimeEnvelope_le N later, classical_cost N later key⟩

/-- The full scalar contract above any classical caller, including the borrowed modulus. -/
public lemma problem_scalar_bounds (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N : Nat} (key : GoodKeyModel N) (η : Real) (etaPositive : 0 < η) (etaLessOne : η < 1) :
    Coordinates N (NativeFiniteRetry.Calibration.retryCount η)
      (problemWithCaller base noQuantum N η) :=
  coordinates_of_ledger key (NativeFiniteRetry.Calibration.realRetryCount_pos η etaPositive
    etaLessOne) _ rfl rfl rfl rfl

omit configuration in
/-- The independent public factoring problem has the same seven scalar allowances. -/
public lemma canonical_problem_scalar_bounds (extra : Nat) (members : 14 ≤ extra)
    {N : Nat} (key : GoodKeyModel N) (η : Real) (positive : 0 < η) (small : η < 1) :
    letI : Configuration := ⟨extra, members⟩
    Coordinates N (NativeFiniteRetry.Calibration.retryCount η)
      (RSA.problem N extra members η positive small) := by
  let configured : Configuration := ⟨extra, members⟩
  let count := NativeFiniteRetry.Calibration.retryCount η
  obtain ⟨resident, auxiliary⟩ := canonical_problemSpace_eq N extra members η positive small
  have width : 0 < arithmeticBits N := (by decide : 0 < 5).trans_le (key_wide N key)
  exact coordinates_of_ledger key (NativeFiniteRetry.Calibration.realRetryCount_pos η
    positive small) _ resident auxiliary (runEventBudget_eq_literal N count width).symm rfl

end ScalarBounds

end

end QuantumAlg.Factoring.RSA
