/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Real.CapacityInput
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Space

/-! # Literal complete-run space allowances at the chosen public capacity -/

namespace QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput

open Execution Canonical Canonical.DeclaredSource.Runtime

noncomputable section

private lemma bank_quantum_axis (width : Nat) (dimension : ℕ+) :
    SpacePool.ofQuantumLayout (layout (CapacityZero.geometryIndex width))
        (.quantumSystems dimension) = if 2 = dimension then 3 * width else 0 := by
  let n := CapacityZero.geometryIndex width
  change (QuantumLayout.uniform (bankQubits n) 2 Fin.val Fin.val_injective).dimensionCount
    dimension = _
  rw [QuantumLayout.dimensionCount_uniform, bankQubits_eq_three_mul,
    CapacityZero.geometry_width]

/-- The actual prepared bank, every retained sample and all live workspace meet the old ceiling. -/
lemma path_resident_le (width : Nat) (positive : 0 < width) (target : Real)
    (path : (run width positive target).code.Path) :
    (run width positive target).code.peakResidentSpace path ≤
      SpacePool.ofCounts (kind := .quantum)
        [(.quantumSystems 2, 3 * width),
          (.classicalBits, CapacityCalibration.shorCount width target * (22 * width + 1) +
            70 * width + 42)] := by
  let count := CapacityCalibration.shorCount width target
  have bounded := CapacityMachine.runAtCount_resident_le (pre width) (noQuantum width)
    width positive (modulusRef width) count path
  refine bounded.trans ?_
  change (CapacityLoop.context (Initialized.bank (pre width) (noQuantum width)
    (CapacityZero.geometryIndex width)) width count).residentSpace +
      CapacityRound.scratchSpace width ≤ _
  rw [CapacityLoop.context_residentSpace, Initialized.bank_resident]
  have base : (pre width).residentSpace = SpacePool.ofShape (.unsignedWord (width + 1)) := by
    unfold pre
    simp only [RuntimeCtx.residentSpace_addBorrowedInput, RuntimeCtx.residentSpace_empty, add_zero]
  rw [base]
  intro axis
  cases axis with
  | classicalBits =>
      simp [SpacePool.ofCounts, CapacityRound.scratchSpace, CapacityLoop.retainedSpace,
        Persistent.additionalSpace, SpacePool.ofShape, CShape.bitWidth, CapacityZero.geometry_width,
        SpacePool.ofQuantumLayout, count]
      omega
  | quantumSystems dimension =>
      simp [SpacePool.ofCounts, CapacityRound.scratchSpace, CapacityLoop.retainedSpace,
        Persistent.additionalSpace, SpacePool.ofShape, bank_quantum_axis, count]

/-- The actual prepared bank, every retained sample and all live workspace meet the old ceiling. -/
lemma path_auxiliary_le (width : Nat) (positive : 0 < width) (target : Real)
    (path : (run width positive target).code.Path) :
    (run width positive target).code.peakAuxiliarySpace path ≤
      SpacePool.ofCounts (kind := .quantum)
        [(.quantumSystems 2, 3 * width),
          (.classicalBits, CapacityCalibration.shorCount width target * (22 * width + 1) +
            70 * width + 42)] := by
  let count := CapacityCalibration.shorCount width target
  have bounded := CapacityMachine.runAtCount_auxiliary_le (pre width) (noQuantum width)
    width positive (modulusRef width) count path
  refine bounded.trans ?_
  change (CapacityLoop.context (Initialized.bank (pre width) (noQuantum width)
    (CapacityZero.geometryIndex width)) width count).auxiliarySpace +
      CapacityRound.scratchSpace width ≤ _
  rw [CapacityLoop.context_auxiliarySpace, Initialized.bank_auxiliary]
  have base : (pre width).auxiliarySpace = 0 := by
    unfold pre
    simp only [RuntimeCtx.auxiliarySpace_addBorrowedInput, RuntimeCtx.auxiliarySpace_empty]
  rw [base]
  intro axis
  cases axis with
  | classicalBits =>
      simp [SpacePool.ofCounts, CapacityRound.scratchSpace, CapacityLoop.retainedSpace,
        Persistent.additionalSpace, SpacePool.ofShape, CShape.bitWidth, CapacityZero.geometry_width,
        SpacePool.ofQuantumLayout, count]
      omega
  | quantumSystems dimension =>
      simp [SpacePool.ofCounts, CapacityRound.scratchSpace, CapacityLoop.retainedSpace,
        Persistent.additionalSpace, SpacePool.ofShape, bank_quantum_axis, count]

end

end QuantumAlg.Factoring.ShorStyle.RealTarget.CapacityInput
