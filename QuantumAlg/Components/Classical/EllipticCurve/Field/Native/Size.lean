/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Add
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Sub
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Mul
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient
import all QuantumAlg.Components.Classical.ConstantWord.Size
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw.Size
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range

/-! # Stored arithmetic and modulus loading in the original fixed-field program -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open NumberTheory.Checked.Native NumberTheory.Checked.SignedReduction.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width sourceWidth : Nat}

private lemma reduceIntoWord_size (spec : ModulusSpec width)
    (input : CInputRef ctx (.unsignedWord sourceWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (reduceIntoWord (model := model) spec input output).size = 4 * width + 11 := by
  change 1 + (1 + (ConstantWord.circuit (model := model) _ spec.modulus).size + 4) = _
  rw [ConstantWord.constantWord_size]
  omega

/-- Actual multiplication includes the product workspace and loaded reduction modulus. -/
lemma mulIntoWord_size (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (mulIntoWord (model := model) spec left right output).size = 4 * width + 14 := by
  change 1 + (1 + 1 + (reduceIntoWord (model := model) spec _ _).size) = _
  rw [reduceIntoWord_size]
  omega

/-- The three widened words and actual loaded reduction are part of the complete addition. -/
lemma addIntoWord_size (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (addIntoWord (model := model) spec left right output).size = 4 * width + 22 := by
  unfold addIntoWord
  refine (withCells_size ctx (additionShapes width) _ (4 * width + 19) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    change 1 + 7 + (reduceIntoWord (model := model) spec _ _).size = _
    rw [reduceIntoWord_size]
    omega
  · simp only [additionShapes, List.length_cons, List.length_nil]
    omega

/-- Both fixed public modulus loads occur in the full subtraction syntax. -/
lemma subIntoWord_size (spec : ModulusSpec width)
    (left right : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (subIntoWord (model := model) spec left right output).size = 8 * width + 32 := by
  unfold subIntoWord
  refine (withCells_size ctx (subtractionShapes width) _ (8 * width + 27) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    let scratch := subtractionScratch cells
    change 1 + (1 + 1 + (1 + 1 +
      (1 + (ConstantWord.circuit (model := model) scratch.modulus spec.modulus).size +
        (1 + 1 + (1 + 1 + 1))))) + (reduceIntoWord (model := model) spec _ _).size = _
    rw [ConstantWord.constantWord_size, reduceIntoWord_size]
    omega
  · simp only [subtractionShapes, List.length_cons, List.length_nil]
    omega

/-- The actual inversion coefficient includes its own load, widened XGCD and signed reduction. -/
lemma coefficientIntoWord_size (spec : ModulusSpec width)
    (input : CInputRef ctx (.unsignedWord width)) (output : CWriteRef ctx (.unsignedWord width)) :
    (coefficientIntoWord (model := model) spec input output).size = 4 * width + 111 := by
  unfold coefficientIntoWord
  refine (withCells_size ctx (coefficientShapes width) _ (4 * width + 107) ?_).trans ?_
  · intro inner cells _distinct transport _separated
    let scratch := coefficientScratch cells
    change 1 + (ConstantWord.circuit (model := model) scratch.modulus spec.modulus).size +
      (1 + (withWidenedXgcd (model := model) _ _ _).size +
        (withSignedReduction (model := model) _ _ _).size) = _
    rw [ConstantWord.constantWord_size, withWidenedXgcd_size, withSignedReduction_size]
    omega
  · simp only [coefficientShapes, List.length_cons, List.length_nil]
    omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native
