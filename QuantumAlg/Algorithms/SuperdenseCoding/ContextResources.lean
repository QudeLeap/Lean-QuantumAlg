/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.Accounting.Space
public import QuantumAlg.Algorithms.SuperdenseCoding.Geometry
import all QuantumAlg.Algorithms.SuperdenseCoding.Geometry
import all QuantumAlg.Core.Execution.Measurement.Cells
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds
import all QuantumAlg.Core.Base.Accounting.Context

/-! # Resident input, result cells and supplied Bell systems -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

/-- All source Bell systems, original message cells and actual measurement cells remain resident. -/
@[expose] public def baseResidentBudget (count : Nat) : SpacePool .quantum
  | .classicalBits => 4 * count
  | .quantumSystems dimension => if dimension = 2 then 2 * count else 0

/-- Only the actual result cells have owned auxiliary roles. -/
@[expose] public def baseAuxiliaryBudget (count : Nat) : SpacePool .quantum
  | .classicalBits => 2 * count
  | .quantumSystems _ => 0

private lemma finiteTwo_bits : CShape.bitWidth (.finite 2) = 1 := by decide

/-- The same live context has exactly 4n classical bits and 2n physical qubits. -/
public lemma superdense_context_resident (count : Nat) :
    (context count).residentSpace = baseResidentBudget count := by
  rw [context, MeasurementCells.context_residentSpace, inputContext,
    RuntimeCtx.residentSpace_addBorrowedInput, quantumContext,
    RuntimeCtx.residentSpace_addSuppliedLayout, RuntimeCtx.residentSpace_empty, add_zero]
  ext axis
  cases axis with
  | classicalBits =>
      change width count * CShape.bitWidth (.finite 2) +
        (count * (CShape.bitWidth (.finite 2) + CShape.bitWidth (.finite 2)) + 0) = 4 * count
      rw [finiteTwo_bits, width_eq]
      omega
  | quantumSystems dimension =>
      change 0 + (0 + (layout count).dimensionCount dimension) = _
      simp only [zero_add]
      have counted := QuantumLayout.dimensionCount_uniform (width count) 2 dimension
        Fin.val Fin.val_injective
      change (layout count).dimensionCount dimension = _ at counted
      rw [counted, width_eq]
      by_cases equal : dimension = 2 <;> simp [baseResidentBudget, equal, eq_comm, Nat.mul_comm]

/-- The original borrowed input and supplied quantum systems add no auxiliary storage. -/
public lemma superdense_context_auxiliary (count : Nat) :
    (context count).auxiliarySpace = baseAuxiliaryBudget count := by
  rw [context, MeasurementCells.context_auxiliarySpace, inputContext,
    RuntimeCtx.auxiliarySpace_addBorrowedInput, quantumContext,
    RuntimeCtx.auxiliarySpace_addSuppliedLayout, RuntimeCtx.auxiliarySpace_empty, add_zero]
  ext axis
  cases axis with
  | classicalBits =>
      change width count * CShape.bitWidth (.finite 2) = 2 * count
      rw [finiteTwo_bits, width_eq]
      omega
  | quantumSystems dimension => rfl

end
end QuantumAlg.SuperdenseCoding.Execution
