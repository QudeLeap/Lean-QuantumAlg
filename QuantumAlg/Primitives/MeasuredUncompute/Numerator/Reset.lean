/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Native
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Parallel
import all QuantumAlg.Components.Encoded.BitGates.Realization
import all QuantumAlg.Components.Gates.Hadamard.Layer.Matrix
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Suffix.Matrix

/-!
# Actual numerator Hadamard, Z writes, and stored-result X reset

The original numerator receives the existing Hadamard layer. Its Z
outcomes are written to the actual finite result cells. Each retained cell
selects the X or identity arm on its own numerator wire in the fixed
parallel layer. The finite label below specifies the selected matrix.
Every numerator, input and EEA history wire remains live throughout
[LYL+26, sec_point_add/sec_point_add.tex:67-81].
-/

namespace QuantumAlg.MeasuredUncompute.NumeratorReset

noncomputable section

variable {environment : OracleModel.empty.Interpretation}

open Execution MAU.Inversion.SharedEEA

/-- A stored finite vector indexes its concrete X corrections in little-endian order. -/
def outcome {width : Nat} (value : CShape.Value (.fixedVector width (.finite 2))) :
    Fin (2 ^ width) :=
  ⟨Nat.ofBits (QubitReadouts.mask value), Nat.ofBits_lt_two_pow _⟩

lemma outcome_bit {width : Nat} (value : CShape.Value (.fixedVector width (.finite 2)))
    (index : Fin width) :
    (outcome value).val.testBit index.val = QubitReadouts.mask value index := by
  exact Nat.testBit_ofBits_lt (QubitReadouts.mask value) index.val index.isLt

/-- The selected parallel reset uses only the numerator after the complete source frame. -/
def member (width : Nat) (value : CShape.Value (.fixedVector width (.finite 2))) :
    UnitaryCircuit AlgorithmGate.model .empty (InverseRuntimeFrame.source width) :=
  UnitaryCircuit.onCanonicalBinarySuffix (encoding width).width
    (NumeratorResetParallel.program (outcome value))

/-- The same selected native sequence resets Y and preserves the entire remaining source label. -/
lemma member_ket (width : Nat) (value : CShape.Value (.fixedVector width (.finite 2)))
    (frame : Fin (2 ^ (encoding width).width)) :
    ((member width value).binaryMatrix environment).apply
      (NormalizedVector.ket (R := Qubits (OutputCopy.encoding width).width)
        (prodEquiv (frame, outcome value))) =
      NormalizedVector.ket (R := Qubits (OutputCopy.encoding width).width)
        (prodEquiv (frame, 0)) := by
  rw [member]
  change ((UnitaryCircuit.onCanonicalBinarySuffix (encoding width).width
      (NumeratorResetParallel.program (outcome value))).binaryMatrix environment).apply
        (NormalizedVector.ket (R := Qubits ((encoding width).width + width))
          (prodEquiv (frame, outcome value))) =
      NormalizedVector.ket (R := Qubits ((encoding width).width + width))
        (prodEquiv (frame, 0))
  rw [UnitaryCircuit.onCanonicalBinarySuffix_binaryMatrix,
    ← NormalizedVector.tensor_ket, UnitaryOperator.tensor_apply_tensor,
    UnitaryOperator.one_apply]
  rw [NumeratorResetParallel.program_binary_ket, NormalizedVector.tensor_ket]

/-- Read the actual finite outcomes and execute precisely their selected parallel X layer. -/
def reset (width : Nat) (allowAllocation : Bool := true) :
    Circuit (.quantum AlgorithmGate.model .empty) (NumeratorMeasurement.context width)
      (NumeratorMeasurement.context width) allowAllocation :=
  Native.code width allowAllocation

/-- The native Hadamard layer acts only on the original numerator word. -/
def hadamardMember (width : Nat) :
    UnitaryCircuit AlgorithmGate.model .empty (InverseRuntimeFrame.source width) :=
  UnitaryCircuit.onCanonicalBinarySuffix (encoding width).width
    (Gate.HadamardLayer.circuit .empty width)

/-- Execute that same Hadamard layer in the actual shared runtime context. -/
def hadamard (width : Nat) (allowAllocation : Bool := true) :
    Circuit (.quantum AlgorithmGate.model .empty) (NumeratorMeasurement.context width)
      (NumeratorMeasurement.context width) allowAllocation :=
  NumeratorRuntime.code width (hadamardMember width) allowAllocation

/-- Actual H gates, actual Z writes, then the fixed parallel correction on those cells. -/
def code (width : Nat) (allowAllocation : Bool := true) :
    Circuit (.quantum AlgorithmGate.model .empty) (NumeratorMeasurement.context width)
      (NumeratorMeasurement.context width) allowAllocation :=
  .seq (hadamard width allowAllocation)
    (.seq (Circuit.measurementSequence (NumeratorMeasurement.readouts width))
      (reset width allowAllocation))

/-- The actual correction charges precisely its selected native X gates. -/
lemma reset_cost (width : Nat) (path : (reset width).Path) :
    (reset width).resourcePool path = Native.selectedCount width true path •
      ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
        (.gate .singleQubit) :=
  Native.code_cost width true path

/-- Its independent allowance contains at most one X correction per existing numerator bit. -/
lemma reset_budget_at (width : Nat) (allowAllocation : Bool)
    (path : (reset width allowAllocation).Path) :
    (reset width allowAllocation).resourcePool path ≤ width •
      ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
        (.gate .singleQubit) := by
  obtain ⟨chosen, bound, exactPool⟩ := Native.code_pool width allowAllocation path
  change (Native.code width allowAllocation).resourcePool path ≤ _
  rw [exactPool]
  apply ResourcePool.le_iff_count.mpr
  intro event
  rw [ResourcePool.count_nsmul, ResourcePool.count_nsmul]
  exact Nat.mul_le_mul_right _ bound

/-- The default correction fits the same independent X allowance. -/
lemma reset_budget (width : Nat) (path : (reset width).Path) :
    (reset width).resourcePool path ≤ width •
      ResourcePool.singleton (model := .quantum AlgorithmGate.model .empty)
        (.gate .singleQubit) :=
  reset_budget_at width true path

end

end QuantumAlg.MeasuredUncompute.NumeratorReset
