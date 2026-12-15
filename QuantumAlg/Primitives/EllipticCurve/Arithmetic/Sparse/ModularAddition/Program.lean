/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Carry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Program
import all QuantumAlg.Primitives.MAU.Addition.TTK.Comparison

/-!
# Native modular addition from sum carry correction and comparison
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

/-- The four literal native stages on the unchanged physical frame. -/
def additionGates (params : Parameters) : List (GateSpec (encoding params)) :=
  MAU.Addition.TTK.overflowGates (width params) ++ (complementCarryGates params) ++
    (sparseComplementGates params) ++ MAU.Addition.TTK.comparisonGates (width params)

/-- No new resident word or work bit is allocated by the native body. -/
def additionProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (additionGates params)

/-- The exact all-label action, before imposing the canonical clean-flag boundary. -/
def additionStep (params : Parameters) (state : (Registers params)) : (Registers params) :=
  MAU.Addition.TTK.comparisonOutput
    ((sparseComplementStep params) ((complementCarryStep params) (MAU.Addition.TTK.overflowOutput
      state)))

lemma additionGates_step (params : Parameters) (state : (Registers params)) :
    stepList (additionGates params) state = (additionStep params) state := by
  simp only [additionGates, stepList_append, MAU.Addition.TTK.ttkOverflow_step,
    complementCarryGates_step, sparseComplementGates_step, MAU.Addition.TTK.ttkComparison_step,
    additionStep]

/-- The actual complete native composition preserves every amplitude and phase. -/
lemma addition_realizes (params : Parameters) (environment : OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (additionProgram params) environment (additionStep
      params) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (additionGates params)
    (additionGates_step params) environment

/-- Every actual instruction in the inverse is required for complete restoration. -/
lemma addition_reverse_restores (params : Parameters) (state : (Registers params)) :
    stepList (additionGates params).reverse ((additionStep params) state) = state := by
  rw [← additionGates_step]
  exact stepList_reverse_stepList (additionGates params) state

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
