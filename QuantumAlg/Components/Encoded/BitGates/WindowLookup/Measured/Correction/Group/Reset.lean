/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Correction.Group.Assembly
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readout
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Readouts.Resources
import all QuantumAlg.Core.Execution.Circuit.Allocation

/-! # Actual result-word reset with fixed shared-cell corrections -/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {width : Nat}
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (target : Word encoding width)
  (distinct : Function.Injective (fun index => (target.bit index).wire))
  (output : Fin width → CWriteRef ctx (.finite 2)) (mask : CWriteRef ctx (.bits width))

/-- Execute the original H, Z readouts and paid mask, followed by fixed native corrections. -/
def measuredResetWordGrouped :
    Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) ctx ctx false :=
  (Circuit.unitary (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    (wordHadamardProgram physical oracles target distinct))).seq
    ((Circuit.measurementSequence (resultReadouts physical sameWires target output)).seq
      ((MaskParity.instruction (resultPackOp output mask)).seq
        (resultGroupedCorrection physical sameWires target output oracles distinct services)))

/-- The original H layer and grouped correction use at most two quantum steps. -/
lemma measuredResetWordGrouped_quantumTime_le
    (path : (measuredResetWordGrouped (oracles := oracles) (services := services)
      physical sameWires target distinct output mask).Path) :
    (measuredResetWordGrouped physical sameWires target distinct output mask).quantumTime path
      ≤ 2 := by
  dsimp only [measuredResetWordGrouped, Circuit.Path] at path
  have hBound : (wordHadamardProgram physical oracles target distinct).evaluatedEventDepth
      (fun _ => 1) ≤ 1 := by
    rw [wordHadamardProgram, UnitaryCircuit.placeAt_evaluatedEventDepth,
      Gate.HadamardLayer.hadamardLayer_circuit_unit_depth]
    split <;> omega
  have first := placed_quantumTime_le (services := services) physical sameWires _ hBound path.1
  have middle := resultReadouts_quantumTime (oracles := oracles) (services := services)
    physical sameWires target output path.2.1
  have last := resultGroupedCorrection_quantumTime_le physical sameWires target output oracles
    distinct services path.2.2.2
  change _ + (_ + (0 + _)) ≤ 2
  exact Nat.add_le_add first (Nat.add_le_add (Nat.le_of_eq middle)
    (Nat.add_le_add_left last 0))

/-- The complete original quantum and classical contexts remain live throughout the reset. -/
lemma measuredResetWordGrouped_spaces
    (path : (measuredResetWordGrouped (oracles := oracles) (services := services)
      physical sameWires target distinct output mask).Path) :
    (measuredResetWordGrouped physical sameWires target distinct output mask).peakResidentSpace
      path = ctx.residentSpace ∧
    (measuredResetWordGrouped physical sameWires target distinct output mask).peakAuxiliarySpace
      path = ctx.auxiliarySpace :=
  ⟨Circuit.fixed_peakResidentSpace _ _, Circuit.fixed_peakAuxiliarySpace _ _⟩

end

end QuantumAlg.EncodedBit.WindowLookup
