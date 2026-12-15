/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Correction
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Correction.Fixed
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Size
import all QuantumAlg.Components.Encoded.BitGates.Word.PhaseCorrection.Stored.Size
import all QuantumAlg.Components.GateModel.Algorithm.Adjoint.Size
import Lean.Elab.Tactic.Omega

/-! # Width-only size bound for the actual fixed numerator correction -/

namespace QuantumAlg.MeasuredUncompute.NumeratorCorrection

open Execution MAU.Inversion.SharedEEA MAU.Multiplication EncodedBit.Word

noncomputable section

/-- The two actual product passes and every stored phase arm contribute to the static budget. -/
def sizeBound (width : Nat) : Nat :=
  21 + 10 * width + 3 * (width * (2 * VariableGidney.stageEventBound width + 2))

private lemma total_size_le (width productCost forward backward phase : Nat)
    (loaded : forward ≤ 4 + productCost) (inverted : backward + 1 ≤ 2 * forward)
    (phaseSteps : phase ≤ 2 + 10 * width) :
    1 + (3 + forward) + (1 + phase + (3 + backward)) ≤
      21 + 10 * width + 3 * productCost := by
  omega

/-- The literal adjoint may add reversal nodes, all covered by the independent bound. -/
lemma code_size_le (width : Nat) (modulus : Fin (2 ^ width + 1)) :
    (code width modulus).size ≤ sizeBound width := by
  let compute := ReusedProduct.compute width modulus
  let reverse := Fixed.undo width modulus
  have placedCompute : compute.size =
      1 + (NativeProductFrame.program width modulus).size := by
    unfold compute ReusedProduct.compute EncodedBit.FullPlacement.place
    exact UnitaryCircuit.unitaryCircuit_placeAt_size _ _ _ _ _
  have product := NativeProductFrame.program_size_le width modulus
  have computeBound :
      compute.size ≤ 4 + width * (2 * VariableGidney.stageEventBound width + 2) := by
    rw [placedCompute]
    simpa only [← Nat.add_assoc] using (Nat.add_le_add_left product 1)
  have inverse : reverse.size + 1 ≤ 2 * compute.size :=
    AlgorithmGate.oracleFreeAdjoints_size_le .empty compute
  have phases : (Fixed.phaseCode width).size ≤ 2 + 10 * width := by
    change (PhaseCorrection.Stored.code (services := .empty) (operations := .empty)
      (allowAllocation := true) (NumeratorMeasurement.input width)
      (fun index => NumeratorRuntime.program width (Fixed.phaseGate width index))
      (List.finRange width)).size ≤ _
    have size := PhaseCorrection.Stored.code_size_le (services := .empty)
      (operations := .empty) (allowAllocation := true) (NumeratorMeasurement.input width)
      (fun index => NumeratorRuntime.program width (Fixed.phaseGate width index))
      3 (by decide) (fun index => by
        have placed := NumeratorRuntime.code_size width (Fixed.phaseGate width index)
        change 1 + (NumeratorRuntime.program width (Fixed.phaseGate width index)).size =
          3 + (Fixed.phaseGate width index).size at placed
        have gateSize : (Fixed.phaseGate width index).size = 1 := rfl
        omega) (List.finRange width)
    simpa only [List.length_finRange] using size
  have forwardSize := NumeratorRuntime.code_size width compute
  have reverseSize := NumeratorRuntime.code_size width reverse
  change 1 + (NumeratorRuntime.code width compute).size +
    (1 + (Fixed.phaseCode width).size + (NumeratorRuntime.code width reverse).size) ≤ _
  rw [forwardSize, reverseSize]
  exact total_size_le width _ compute.size reverse.size (Fixed.phaseCode width).size
    computeBound inverse phases

end

end QuantumAlg.MeasuredUncompute.NumeratorCorrection
