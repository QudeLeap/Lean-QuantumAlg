/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Runtime.Size
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Native.Size
import all QuantumAlg.Components.Gates.Hadamard.Layer.Size
import Lean.Elab.Tactic.Omega
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset

/-! # Static size of the actual measurement and fixed reset stages -/

namespace QuantumAlg.MeasuredUncompute

open Execution MAU.Inversion.SharedEEA

noncomputable section

private lemma allocation_size {model : ExecutionModel} (ctx : RuntimeCtx model.kind)
    (count : Nat) : (MeasurementCells.allocate (model := model) ctx 2 count).size =
      2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change 1 + (MeasurementCells.allocate (model := model) ctx 2 count).size + 1 = _
      rw [ih]
      omega

/-- Each real retained result cell contributes its allocation and sequence nodes. -/
lemma NumeratorMeasurement.allocate_size (width : Nat) :
    (NumeratorMeasurement.allocate width).size = 2 * width + 1 :=
  allocation_size (model := .quantum AlgorithmGate.model .empty)
    (InversePreparation.after width) width

private lemma measurement_size {ctx : RuntimeCtx .quantum} (allowAllocation : Bool)
    (readouts : List (ZReadout ctx)) :
    (Circuit.measurementSequence (gates := AlgorithmGate.model) (oracles := .empty)
      (operations := .empty) (classicalOracles := .empty) (allowAllocation := allowAllocation)
      readouts).size = 2 * readouts.length + 1 := by
  induction readouts with
  | nil => rfl
  | cons next rest ih =>
      change 1 + 1 + (Circuit.measurementSequence (gates := AlgorithmGate.model)
        (oracles := .empty) (operations := .empty) (classicalOracles := .empty)
        (allowAllocation := allowAllocation) rest).size = _
      rw [ih, List.length_cons]
      omega

private lemma hadamard_size (width : Nat) (allowAllocation : Bool) :
    (NumeratorReset.hadamard width allowAllocation).size = 2 * width + 5 := by
  unfold NumeratorReset.hadamard
  have suffix : (NumeratorReset.hadamardMember width).size =
      1 + (Gate.HadamardLayer.circuit .empty width).size :=
    UnitaryCircuit.unitaryCircuit_onCanonicalBinarySuffix_size (encoding width).width
      (Gate.HadamardLayer.circuit .empty width)
  rw [NumeratorRuntime.code_size width (NumeratorReset.hadamardMember width) allowAllocation,
    suffix, Gate.HadamardLayer.circuit_size OracleModel.empty width]
  omega

/-- The stored circuit includes all H gates, all Z writes and both correction arms on each wire. -/
lemma NumeratorReset.code_size_le (width : Nat) (allowAllocation : Bool := true) :
    (NumeratorReset.code width allowAllocation).size ≤ 10 * width + 11 := by
  let measured : Circuit (.quantum AlgorithmGate.model .empty)
      (NumeratorMeasurement.context width) (NumeratorMeasurement.context width) allowAllocation :=
    Circuit.measurementSequence (NumeratorMeasurement.readouts width)
  have measuredSize : measured.size = 2 * width + 1 := by
    have actual := measurement_size allowAllocation (NumeratorMeasurement.readouts width)
    simpa only [measured, NumeratorMeasurement.readouts,
      QubitReadouts.readouts, List.length_ofFn] using actual
  have feedback := NumeratorReset.Native.code_size width allowAllocation
  change 1 + (NumeratorReset.hadamard width allowAllocation).size +
    (1 + measured.size + (NumeratorReset.Native.code width allowAllocation).size) ≤ _
  rw [hadamard_size, measuredSize, feedback]
  split <;> omega

end

end QuantumAlg.MeasuredUncompute
