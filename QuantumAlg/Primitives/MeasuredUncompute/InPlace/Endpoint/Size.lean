/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Division
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Multiplication
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Correction.Fixed.Size
import all QuantumAlg.Primitives.MeasuredUncompute.Numerator.Reset.Size
import Lean.Elab.Tactic.Omega

/-! # Complete fixed syntax bounds for measured in-place arithmetic -/

namespace QuantumAlg.MeasuredUncompute.InPlaceSize

open Execution MAU.Inversion.SharedEEA MAU.Multiplication

noncomputable section

private def productCost (width : Nat) : Nat :=
  width * (2 * VariableGidney.stageEventBound width + 2)

/-- Preparation, retained allocation and all six actual work stages fit this width-only limit. -/
def limit (width : Nat) : Nat :=
  2 * InputPreparation.auxiliaryWidth width + 18 * width + 43 +
    4 * ForwardResources.inPlaceBound width + productCost width +
      NumeratorCorrection.sizeBound width

private lemma placed_le (width : Nat)
    (body : UnitaryCircuit AlgorithmGate.model .empty (InverseRuntimeFrame.source width))
    (bound : Nat) (bounded : body.size ≤ bound) :
    (NumeratorRuntime.code width body).size ≤ 3 + bound :=
  (NumeratorRuntime.code_size width body).le.trans (Nat.add_le_add_left bounded 3)

private lemma total_le (width initialization allocation forward product reset backward phase
    swap : Nat)
    (initialized : initialization ≤ 2 * InputPreparation.auxiliaryWidth width + 5)
    (allocated : allocation ≤ 2 * width + 1)
    (first : forward ≤ 3 + (2 * ForwardResources.inPlaceBound width + 1))
    (multiplied : product ≤ 3 + (3 + productCost width))
    (resetBounded : reset ≤ 10 * width + 11)
    (restored : backward ≤ 3 + (2 * ForwardResources.inPlaceBound width + 1))
    (phaseBounded : phase ≤ NumeratorCorrection.sizeBound width)
    (swapped : swap ≤ 3 + (6 * width + 2)) :
    initialization + allocation + forward + product + reset + backward + phase + swap + 7 ≤
      limit width := by
  unfold limit
  omega

/-- Division counts the stored feedback arms within the literal, complete execution sequence. -/
lemma division_size_le (modulus : Nat) (prime : Nat.Prime modulus) :
    (InPlaceDivision.code modulus prime).size ≤ limit modulus.size := by
  let w := modulus.size
  let modulusWord := InPlaceArithmetic.modulusWord modulus
  have first : (InPlaceDivision.forward modulus prime).size ≤
      3 + (2 * ForwardResources.inPlaceBound w + 1) :=
    placed_le w (NativeEEAFrame.forward modulus prime) _
      (NativeEEAFrame.forward_size_le modulus prime)
  have product : (InPlaceDivision.product modulus).size ≤ 3 + (3 + productCost w) :=
    placed_le w (NativeProductFrame.program w modulusWord) _
      (NativeProductFrame.program_size_le w modulusWord)
  have backward : (InPlaceDivision.backward modulus prime).size ≤
      3 + (2 * ForwardResources.inPlaceBound w + 1) :=
    placed_le w (NativeEEAFrame.backward modulus prime) _
      (NativeEEAFrame.backward_size_le modulus prime)
  have swap : (InPlaceDivision.swap w).size ≤ 3 + (6 * w + 2) :=
    placed_le w (FrameSwap.program w) _ (FrameSwap.program_size w).le
  have total := total_le w _ _ _ _ _ _ _ _
    (InPlacePreparation.circuit_size_le modulus) (NumeratorMeasurement.allocate_size w).le
    first product (NumeratorReset.code_size_le w) backward
    (NumeratorCorrection.code_size_le w modulusWord) swap
  change 1 + (InPlacePreparation.circuit modulus).size +
    (1 + (NumeratorMeasurement.allocate w).size +
      (1 + (InPlaceDivision.forward modulus prime).size +
        (1 + (InPlaceDivision.product modulus).size +
          (1 + (NumeratorReset.code w).size +
            (1 + (InPlaceDivision.backward modulus prime).size +
              (1 + (NumeratorCorrection.code w modulusWord).size +
                (InPlaceDivision.swap w).size)))))) ≤ limit w
  omega

/-- Multiplication charges the same complete stage allowances in its actual order. -/
lemma multiplication_size_le (modulus : Nat) (prime : Nat.Prime modulus) :
    (InPlaceMultiplication.code modulus prime).size ≤ limit modulus.size := by
  let w := modulus.size
  let modulusWord := InPlaceArithmetic.modulusWord modulus
  have first : (InPlaceMultiplication.forward modulus prime).size ≤
      3 + (2 * ForwardResources.inPlaceBound w + 1) :=
    placed_le w (NativeReusedEEA.forward modulus prime) _
      (NativeReusedEEA.forward_size_le modulus prime)
  have product : (InPlaceMultiplication.product modulus).size ≤ 3 + (3 + productCost w) :=
    placed_le w (NativeProductFrame.program w modulusWord) _
      (NativeProductFrame.program_size_le w modulusWord)
  have backward : (InPlaceMultiplication.backward modulus prime).size ≤
      3 + (2 * ForwardResources.inPlaceBound w + 1) :=
    placed_le w (NativeEEAFrame.backward modulus prime) _
      (NativeEEAFrame.backward_size_le modulus prime)
  have swap : (InPlaceMultiplication.swap w).size ≤ 3 + (6 * w + 2) :=
    placed_le w (FrameSwap.program w) _ (FrameSwap.program_size w).le
  have total := total_le w _ _ _ _ _ _ _ _
    (InPlacePreparation.circuit_size_le modulus) (NumeratorMeasurement.allocate_size w).le
    first product (NumeratorReset.code_size_le w) backward
    (NumeratorCorrection.code_size_le w modulusWord) swap
  change 1 + (InPlacePreparation.circuit modulus).size +
    (1 + (NumeratorMeasurement.allocate w).size +
      (1 + (InPlaceMultiplication.product modulus).size +
        (1 + (NumeratorReset.code w).size +
          (1 + (InPlaceMultiplication.forward modulus prime).size +
            (1 + (NumeratorCorrection.code w modulusWord).size +
              (1 + (InPlaceMultiplication.backward modulus prime).size +
                (InPlaceMultiplication.swap w).size)))))) ≤ limit w
  omega

end

end QuantumAlg.MeasuredUncompute.InPlaceSize
