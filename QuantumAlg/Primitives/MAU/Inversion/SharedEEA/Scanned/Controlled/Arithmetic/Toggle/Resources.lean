/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Toggle
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Counts.Source
import all
  QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Arithmetic.Conjunction.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Resources
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Arithmetic.Geometry.Coefficient.Runtime.Resources
import all QuantumAlg.Components.Encoded.BitGates.Predicate.Compute.Resources

/-! # Native coordinates of the actual selected arithmetic guard -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticGeometry

noncomputable section

open EncodedBit NumberTheory.SharedEEA

/-- These exact P-256 native counts belong to the actual full metadata preparation. -/
lemma p256_remainderProgram_counts :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (remainderProgram 256 (by decide)).eventCost = 60 ∧
      ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
        (remainderProgram 256 (by decide)).eventCost = 147 := by
  rw [remainderProgram_toffoli_count, remainderProgram_cnot_count]
  decide

/-- P-256 duration follows the actual parallel native metadata dependencies. -/
lemma p256_remainderProgram_quantumTime_le :
    (remainderProgram 256 (by decide)).evaluatedEventDepth Resource.Event.quantumDuration ≤
      152 := by
  have actual := remainderProgram_quantumTime_le 256 (by decide) (by decide)
  have numeric : (Word.constantOneIndices (remainderConstant 256).toFin).length +
      3 * (5 * (fullWidth 256) - 5) = 152 := by decide
  exact numeric ▸ actual

/-- P-256 metadata geometry uses exactly 387 Toffolis for this complete paid phase selection. -/
lemma runtimeCoefficientProgram_p256_toffoli :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
        (runtimeCoefficientProgram 256 (by decide)).eventCost = 387 := by
  rw [runtimeCoefficientProgram_toffoli_count]
  rfl

/-- The complete actual P-256 runtime coefficient geometry has four native CNOTs. -/
lemma p256_runtimeCoefficientProgram_cnot_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (runtimeCoefficientProgram 256 (by decide)).eventCost = 4 := by
  rw [runtimeCoefficientProgram, GateSpec.programList_cnot_count_eq_sum,
    runtimeCoefficientGates_cnot_count]
  decide

/-- Both actual phase masks remain charged in the complete emitted program. -/
lemma p256_runtimeCoefficientProgram_singleQubit_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (runtimeCoefficientProgram 256 (by decide)).eventCost = 2 := by
  rw [runtimeCoefficientProgram, GateSpec.programList_x_count_eq_sum,
    runtimeCoefficientGates_x_count]

/-- The actual serial runtime geometry charges all three native coordinates. -/
lemma p256_runtimeCoefficientProgram_quantumTime :
    (runtimeCoefficientProgram 256 (by decide)).evaluatedEventDepth
      Resource.Event.quantumDuration = 393 := by
  have native := GateSpec.primitiveEventCount_programList
    (layout := QubitLayout.canonical _) (oracles := .empty)
    (runtimeCoefficientGates 256 (by decide))
  change GateSpec.primitiveEventCount (runtimeCoefficientProgram 256 (by decide)) = _ at native
  rw [GateSpec.primitiveEventCount, runtimeCoefficientProgram_p256_toffoli,
    p256_runtimeCoefficientProgram_cnot_count,
    p256_runtimeCoefficientProgram_singleQubit_count] at native
  rw [runtimeCoefficientProgram, GateSpec.programList_quantumTime, ← native]

/-- The complete three-subtraction remainder geometry retains the public loader's two X gates. -/
lemma p256_remainderProgram_singleQubit_count :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (remainderProgram 256 (by decide)).eventCost = 2 := by
  simp only [remainderProgram, UnitaryCircuit.seq_eventCost, ResourcePool.count_add,
    subtractProgram_singleQubit_count, Nat.add_zero, constantProgram_singleQubit_count]
  decide

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ArithmeticGeometry

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticToggle

noncomputable section

open EncodedBit

private lemma p256_geometry_toffoli_count (coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (geometryProgram 256 (by decide) coefficient).eventCost =
        if coefficient then 387 else 60 := by
  cases coefficient
  · exact ArithmeticGeometry.p256_remainderProgram_counts.1
  · exact ArithmeticGeometry.runtimeCoefficientProgram_p256_toffoli

/-- Both complete geometry words and all four native conjunction calls are charged. -/
lemma p256_program_toffoli_count (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (program 256 (by decide) signed coefficient).eventCost =
        2 * (if coefficient then 387 else 60) + 1064 +
          8 * ArithmeticGuard.p256_phaseToffoli signed coefficient := by
  change ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
    (PredicateCompute.program
      (ControlledFrame.liftProgram 256 (geometryProgram 256 (by decide) coefficient))
      (ControlledArithmeticConjunction.program 256 signed coefficient)).eventCost = _
  rw [PredicateCompute.program_eventCost, ResourcePool.count_add, ResourcePool.count_nsmul,
    ControlledFrame.liftProgram_eventCost, p256_geometry_toffoli_count,
    ControlledArithmeticConjunction.p256_program_toffoli_count]
  omega

private lemma p256_geometry_cnot_count (coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (geometryProgram 256 (by decide) coefficient).eventCost =
        if coefficient then 4 else 147 := by
  cases coefficient
  · exact ArithmeticGeometry.p256_remainderProgram_counts.2
  · exact ArithmeticGeometry.p256_runtimeCoefficientProgram_cnot_count

private lemma p256_geometry_singleQubit_count (coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (geometryProgram 256 (by decide) coefficient).eventCost = 2 := by
  cases coefficient
  · exact ArithmeticGeometry.p256_remainderProgram_singleQubit_count
  · exact ArithmeticGeometry.p256_runtimeCoefficientProgram_singleQubit_count

private lemma p256_geometry_quantumTime_le (coefficient : Bool) :
    (geometryProgram 256 (by decide) coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤ if coefficient then 393 else 152 := by
  cases coefficient
  · exact ArithmeticGeometry.p256_remainderProgram_quantumTime_le
  · exact ArithmeticGeometry.p256_runtimeCoefficientProgram_quantumTime.le

/-- Both complete geometry orientations and all actual mask-controlled CNOTs are charged. -/
lemma p256_program_cnot_count (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (program 256 (by decide) signed coefficient).eventCost =
        2 * (if coefficient then 4 else 147) + 1050 +
          2 * ArithmeticGuard.p256_phaseSingleQubit signed coefficient := by
  rw [program, PredicateCompute.program_eventCost, ResourcePool.count_add,
    ResourcePool.count_nsmul, ControlledFrame.liftProgram_eventCost,
    p256_geometry_cnot_count, ControlledArithmeticConjunction.p256_program_cnot_count]
  omega

/-- Native validity-fork X gates and both geometry masks remain in the same actual toggle. -/
lemma p256_program_singleQubit_count (signed coefficient : Bool) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (program 256 (by decide) signed coefficient).eventCost = 1072 := by
  rw [program, PredicateCompute.program_eventCost, ResourcePool.count_add,
    ResourcePool.count_nsmul, ControlledFrame.liftProgram_eventCost,
    p256_geometry_singleQubit_count,
    ControlledArithmeticConjunction.p256_program_singleQubit_count]

/-- The whole native compute/conjunction/adjoint schedule retains the parallel geometry bound. -/
lemma p256_program_quantumTime_le (signed coefficient : Bool) :
    (program 256 (by decide) signed coefficient).evaluatedEventDepth
      Resource.Event.quantumDuration ≤
        2 * (if coefficient then 393 else 152) + 3182 +
          2 * ArithmeticGuard.p256_phaseSingleQubit signed coefficient +
            8 * ArithmeticGuard.p256_phaseToffoli signed coefficient := by
  have geometry := p256_geometry_quantumTime_le coefficient
  rw [program, PredicateCompute.program_quantumTime, ControlledFrame.liftProgram_quantumTime,
    ControlledArithmeticConjunction.p256_program_quantumTime]
  omega

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledArithmeticToggle
