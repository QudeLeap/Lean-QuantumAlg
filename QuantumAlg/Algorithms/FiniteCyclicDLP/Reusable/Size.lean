/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Expansion
public import QuantumAlg.Util.FiniteCyclicDLP
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Size
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Context
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Reusable.Program
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Circuit
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import QuantumAlg.Core.Execution.Circuit.Size.Range
import QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import QuantumAlg.Core.Execution.Measurement.Size
import QuantumAlg.Primitives.QFT.Native.Size
import all QuantumAlg.Primitives.ZReset.Bank
import all QuantumAlg.Primitives.ZReset.Sequence
import QuantumAlg.Primitives.ZReset.Size

/-! # Stored preparation, sampling, measurement and reset of a reusable bank -/

namespace QuantumAlg.FiniteCyclicDLP.Reusable

open Execution

noncomputable section

private lemma binaryReset_size {ctx : RuntimeCtx .quantum} {oracles : OracleModel}
    (bits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    (steps : List (ZReadout ctx)) :
    (ZReset.sequence (ZReset.Bank.implementations (oracles := oracles) bits) steps
      operations services).size ≤ 8 * steps.length + 1 := by
  induction steps with
  | nil =>
    simpa only [ZReset.sequence, Circuit.circuit_id_size, List.length_nil, Nat.mul_zero,
      Nat.zero_add] using Nat.le_refl 1
  | cons head tail previous =>
    have correction (amount : Fin (ctx.quantumLayout.wire head.wire).dimension) :
        ((ZReset.Bank.implementations (oracles := oracles) bits head.wire) amount).circuit.size ≤
          1 := by
      change (QuditShift.qubitShiftCircuit ctx.quantumLayout head.wire (bits head.wire)
        oracles amount).size ≤ 1
      rw [QuditShift.qubitShiftCircuit]
      split <;> exact le_rfl
    have headSize := ZReset.circuit_size_le (allowAllocation := true) (operations := operations)
      (services := services) head.wire head.output
      (ZReset.Bank.implementations (oracles := oracles) bits head.wire) 1 correction
    have dimension : ((ctx.quantumLayout.wire head.wire).dimension : Nat) = 2 :=
      congrArg PNat.val (bits head.wire)
    rw [ZReset.sequence, Circuit.circuit_seq_size, List.length_cons]
    omega

universe u

variable {G : Type u} [Group G]

private lemma paired_size (P : KnownOrderProblem G)
    (left : UnitaryCircuit AlgorithmGate.model (Binary.Oracle.model P) (OrderPreparation.layout P))
    (right : UnitaryCircuit AlgorithmGate.model (Binary.Oracle.model P)
      (Binary.Circuit.secondLayout P)) :
    (Binary.Circuit.withWorkspace P (Binary.Circuit.pairCircuit P left right)).size =
      3 + left.size + right.size := by
  simp only [Binary.Circuit.withWorkspace, Binary.Circuit.pairCircuit,
    OrderPreparation.Native.castLayout_size, OrderPreparation.Native.tensor_size,
    UnitaryCircuit.unitaryCircuit_identity_size]
  omega

variable [Fintype G]

/-- Both preparation words, both inverse transforms and the complete reset are stored. -/
public def roundCodeSize (P : KnownOrderProblem G) (expansion : OrderExpansion P.order) : Nat :=
  15 + 2 * OrderPreparation.Native.intrinsicCodeAllowance expansion +
    2 * QuantumFourierTransform.Native.inverseCodeSize (OrderPreparation.width P) +
    2 * sampleWidth P + 8 * bankWidth P

/-- The static allowance includes the actual stored correction arms at every reset position. -/
lemma round_size_le (P : KnownOrderProblem G) {count : Nat} (slot : Fin count)
    (expansion : OrderExpansion P.order) :
    (round P slot expansion).size ≤ roundCodeSize P expansion := by
  have prep := OrderPreparation.Native.source_preparation_size_le
    (Binary.Oracle.model P) P expansion
  have inverse := QuantumFourierTransform.Native.inverseCircuit_size_le
    (Binary.Oracle.model P) (OrderPreparation.width P)
  have query : (Binary.Oracle.circuit AlgorithmGate.model P).size = 1 := rfl
  have resetBound : (reset P count).size ≤ 8 * bankWidth P + 1 := by
    unfold reset ZReset.Bank.code
    simpa only [ZReset.Bank.zResetBank_readouts_length, context_systemCount] using
      (binaryReset_size (oracles := Binary.Oracle.model P) (qubits P count)
        BitWord.model (ClassicalFiniteGroupOracle.model G)
        (ZReset.Bank.readouts (qubits P count) (scratch P count)))
  rw [round, Circuit.circuit_seq_size, Circuit.circuit_seq_size, Circuit.circuit_unitary_size,
    nativeProgram, Execution.unitaryOfEqualWires_size, Binary.Circuit.circuit,
    UnitaryCircuit.unitaryCircuit_seq_size, UnitaryCircuit.unitaryCircuit_seq_size, query,
    Binary.Circuit.preparations, Binary.Circuit.inverseQFTs, paired_size, paired_size,
    UnitaryCircuit.unitaryCircuit_relabel_size, UnitaryCircuit.unitaryCircuit_relabel_size,
    Circuit.measurementSequence_size, readouts, List.length_ofFn, roundCodeSize]
  omega

/-- One quantum allocation, the retained sample cells and the correction scratch. -/
public def initialCodeSize (P : KnownOrderProblem G) (count : Nat) : Nat :=
  5 + 2 * (count * sampleWidth P)

lemma initialCode_size (P : KnownOrderProblem G) (count : Nat) :
    (initialCode P count).size = initialCodeSize P count := by
  have bank : (preparationCode P).size = 1 := rfl
  have cells := MeasurementCells.allocate_size (model := model P)
    (bankContext P) 2 (count * sampleWidth P)
  have retained : (allocationCode P count).size = 3 + 2 * (count * sampleWidth P) := by
    change 1 + (MeasurementCells.allocate (model := model P) (bankContext P) 2
      (count * sampleWidth P)).size + 1 = _
    rw [cells]
    omega
  rw [initialCode, Circuit.circuit_seq_size, bank, retained, initialCodeSize]
  omega

lemma rounds_size_le (P : KnownOrderProblem G) (count : Nat)
    (expansion : OrderExpansion P.order) :
    (rounds P count expansion).size ≤ 1 + count * (roundCodeSize P expansion + 1) :=
  Circuit.forRange_size_le count (roundCodeSize P expansion)
    (fun slot => round P slot expansion) (fun slot => round_size_le P slot expansion)

end

end QuantumAlg.FiniteCyclicDLP.Reusable
