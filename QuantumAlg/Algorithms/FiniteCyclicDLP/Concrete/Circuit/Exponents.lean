/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Native
public import QuantumAlg.Primitives.QFT.Construction
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Prefix.Matrix
public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix.Matrix
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Native
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Scalar
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents.Readout
import all QuantumAlg.Primitives.QFT.Native.Inverse.Resources
import all QuantumAlg.Primitives.QFT.Native.Inverse.Depth

/-!
# Native exponent preparation and readout circuits

Two actual range-preparation words and two generated inverse Fourier words
occupy consecutive physical intervals. Their matrices, native event pools and
parallel dependency depths come from those same words. The known order itself
determines the preparation's canonical binary expansion.
-/

namespace QuantumAlg.FiniteCyclicDLP.ConcreteCircuitAccess

noncomputable section

universe u

variable {G : Type u} [Group G]

/-- The actual pair acts factorwise on arbitrary subsystem vectors. -/
lemma pairConsecutiveCircuit_applyBinaryVec_tensor
    {gates : GateModel} {oracles : OracleModel}
    {environment : oracles.Interpretation} {n : Nat}
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits n).canonicalPlacement.layout)
    (left right : HilbertVector (Qubits n)) :
    (pairConsecutiveCircuit body).applyBinaryVec environment (HilbertVector.tensor left right) =
      HilbertVector.tensor (body.applyBinaryVec environment left) (body.applyBinaryVec environment
        right) := by
  exact (congrArg (fun operator => UnitaryOperator.applyVec operator
    (HilbertVector.tensor left right)) (pairConsecutiveCircuit_binaryMatrix body)).trans
      (UnitaryOperator.tensor_applyVec_tensor (body.binaryMatrix environment) (body.binaryMatrix
        environment) left right)

/-- Two parallel exact range-uniform preparations from the known order's
canonical expansion, including orders one and powers of two. -/
public def exponentPreparationCircuit (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    UnitaryCircuit AlgorithmGate.model oracles
      (QuantumSignature.qubits (orderWidth P + orderWidth P)).canonicalPlacement.layout :=
  pairConsecutiveCircuit (OrderPreparation.Native.circuit oracles P
    (OrderExpansion.canonical P.order P.order_pos))

/-- The complete zero input is mapped to the two source range-uniform states. -/
lemma exponentPreparationCircuit_apply_zero
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty)
    {environment : oracles.Interpretation} :
    ((exponentPreparationCircuit P oracles).binaryMatrix environment).apply
        (NormalizedVector.ket (R := Qubits (orderWidth P + orderWidth P)) 0) =
      (OrderPreparation.state P).tensor (OrderPreparation.state P) := by
  have zeroPair :
      (NormalizedVector.ket (R := Qubits (orderWidth P)) 0).tensor
          (NormalizedVector.ket (R := Qubits (orderWidth P)) 0) =
        NormalizedVector.ket (R := Qubits (orderWidth P + orderWidth P)) 0 := by
    rw [NormalizedVector.tensor_ket]
    congr 2
  rw [← zeroPair, exponentPreparationCircuit, pairConsecutiveCircuit_binaryMatrix,
    UnitaryOperator.tensor_apply_tensor]
  simp only [OrderPreparation.Native.circuit_apply_zero]

/-- Exact one-qubit count of the two native range preparations. -/
lemma exponentPreparationCircuit_singleQubit_count
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .singleQubit)
        (exponentPreparationCircuit P oracles).eventCost =
      2 * OrderPreparation.singleQubitCount (OrderExpansion.canonical P.order P.order_pos) := by
  simp only [exponentPreparationCircuit, pairConsecutiveCircuit_eventCost, ResourcePool.count_add,
    OrderPreparation.Native.circuit_singleQubit_count]
  omega

/-- Exact CNOT count of the two native range preparations. -/
lemma exponentPreparationCircuit_cnot_count
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .cnot)
        (exponentPreparationCircuit P oracles).eventCost =
      2 * OrderPreparation.cnotCount (OrderExpansion.canonical P.order P.order_pos) := by
  simp only [exponentPreparationCircuit, pairConsecutiveCircuit_eventCost, ResourcePool.count_add,
    OrderPreparation.Native.circuit_cnot_count]
  omega

/-- Range preparation introduces no Toffoli instruction. -/
lemma exponentPreparationCircuit_toffoli_count
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .toffoli)
        (exponentPreparationCircuit P oracles).eventCost = 0 := by
  simp [exponentPreparationCircuit, pairConsecutiveCircuit_eventCost,
    ResourcePool.count_add, OrderPreparation.Native.circuit_toffoli_count]

/-- The preparation makes no declared oracle query. -/
lemma exponentPreparationCircuit_oracle_count
    (P : KnownOrderProblem G) (oracles : OracleModel) (query : oracles.Coordinate) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.oracle query)
        (exponentPreparationCircuit P oracles).eventCost = 0 := by
  simp [exponentPreparationCircuit, pairConsecutiveCircuit_eventCost,
    ResourcePool.count_add, OrderPreparation.Native.circuit_oracle_count]

/-- Both preparations share the actual single-branch unit-duration depth. -/
lemma exponentPreparationCircuit_unit_depth
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    (exponentPreparationCircuit P oracles).evaluatedEventDepth (fun _ => 1) =
      OrderPreparation.unitDepth (OrderExpansion.canonical P.order P.order_pos) := by
  rw [exponentPreparationCircuit, pairConsecutiveCircuit_evaluatedEventDepth,
    OrderPreparation.Native.circuit_unit_depth]

/-- The two actual range-preparation words obey symbolic width-only costs. -/
public lemma exponentPreparationCircuit_widthBounds
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .singleQubit)
        (exponentPreparationCircuit P oracles).eventCost ≤ 22 * orderWidth P ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .cnot)
        (exponentPreparationCircuit P oracles).eventCost ≤ 6 * orderWidth P ∧
      (exponentPreparationCircuit P oracles).evaluatedEventDepth (fun _ => 1) ≤
        10 * orderWidth P + 1 := by
  rcases OrderPreparation.orderPreparation_scalarBounds P
      (OrderExpansion.canonical P.order P.order_pos) with ⟨one, cnot, depth⟩
  change OrderPreparation.singleQubitCount (OrderExpansion.canonical P.order P.order_pos) ≤
    11 * orderWidth P at one
  change OrderPreparation.cnotCount (OrderExpansion.canonical P.order P.order_pos) ≤
    3 * orderWidth P at cnot
  change OrderPreparation.unitDepth (OrderExpansion.canonical P.order P.order_pos) ≤
    10 * orderWidth P + 1 at depth
  constructor
  · rw [exponentPreparationCircuit_singleQubit_count P oracles]
    omega
  constructor
  · rw [exponentPreparationCircuit_cnot_count P oracles]
    omega
  · rw [exponentPreparationCircuit_unit_depth P oracles]
    exact depth

/-- Two actual inverse QFT words on the exponent registers. -/
def exponentReadoutCircuit (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    UnitaryCircuit AlgorithmGate.model oracles
      (QuantumSignature.qubits (orderWidth P + orderWidth P)).canonicalPlacement.layout :=
  pairConsecutiveCircuit (QuantumFourierTransform.Native.inverseCircuit oracles (orderWidth P))

/-- The readout implements exactly the tensor of the two negative-phase Fourier transforms. -/
lemma exponentReadoutCircuit_binaryMatrix
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty)
    {environment : oracles.Interpretation} :
    ((exponentReadoutCircuit P oracles).binaryMatrix environment) =
      (star (QFTOperator (orderWidth P))).tensor
        (star (QFTOperator (orderWidth P))) :=
  Readout.exponentReadoutCircuit_binaryMatrix P oracles

/-- Exact native-coordinate counts of both inverse QFT words. -/
lemma exponentReadoutCircuit_event_count
    (P : KnownOrderProblem G) (oracles : OracleModel)
    (event : Resource.Event (.quantum AlgorithmGate.model oracles)) :
    ResourcePool.count event (exponentReadoutCircuit P oracles).eventCost =
      2 * ((orderWidth P + 3 * (orderWidth P).choose 2) *
          (if .gate .singleQubit = event then 1 else 0) +
        (2 * (orderWidth P).choose 2 + 3 * (orderWidth P / 2)) *
          (if .gate .cnot = event then 1 else 0)) := by
  rw [exponentReadoutCircuit, pairConsecutiveCircuit_eventCost, ResourcePool.count_add]
  exact (congrArg (fun count : Nat => count + count)
    (QuantumFourierTransform.Native.qftNative_inverseCircuit_event_count
      oracles event (orderWidth P))).trans (by omega)

/-- Neither inverse QFT word introduces a Toffoli gate. -/
lemma exponentReadoutCircuit_toffoli_count
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    ResourcePool.count (model := .quantum AlgorithmGate.model oracles) (.gate .toffoli)
      (exponentReadoutCircuit P oracles).eventCost = 0 := by
  rw [exponentReadoutCircuit_event_count]
  simp

/-- Parallel inverse readout has one generated inverse QFT word's depth. -/
lemma exponentReadoutCircuit_unit_depth
    (P : KnownOrderProblem G) (oracles : OracleModel := .empty) :
    (exponentReadoutCircuit P oracles).evaluatedEventDepth (fun _ => 1) =
      orderWidth P + 5 * (orderWidth P).choose 2 +
        (if orderWidth P / 2 = 0 then 0 else 3) := by
  rw [exponentReadoutCircuit, pairConsecutiveCircuit_evaluatedEventDepth]
  exact QuantumFourierTransform.Native.qftNative_inverseCircuit_unit_depth
    oracles (orderWidth P)

end

end QuantumAlg.FiniteCyclicDLP.ConcreteCircuitAccess
