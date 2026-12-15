/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Classical.Retained.Size
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime.Retained
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub.Bounds
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Range
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Complete finite syntax of runtime signed preparation

The exact size includes both stored finite families, their real arithmetic
programs, native copies, all sequence nodes and all lexical and retained
allocations. Public row capacity controls expansion; input values do not.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution ClassicalWorkspace Modular.NativePower Field.Native.Shared
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width length baseCount : Nat}

private lemma multiply_size (left right : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (scopedMultiply (model := model) left right modulus output).size = 7 := rfl

private lemma double_size (frame : CoordinateFrame ctx width length)
    (source destination : Fin length) :
    (frame.runtimeDoubleCircuit (model := model) source destination).size = 282 := by
  rw [CoordinateFrame.runtimeDoubleCircuit, Circuit.forRange_size]
  have slots : ∀ index : Fin 15,
      ((frame.instructions source destination index).runtimeCircuit
        (model := model) frame.modulus).size =
          (![15, 107, 7, 15, 15, 15, 7, 15, 7, 18, 18, 7, 18, 1, 1] : Fin 15 → Nat) index := by
    intro index
    fin_cases index
    · exact sharedAddIntoWord_size _ _ _ _
    · exact sharedCoefficientIntoWord_size _ _ _
    · exact multiply_size _ _ _ _
    · exact sharedAddIntoWord_size _ _ _ _
    · exact sharedAddIntoWord_size _ _ _ _
    · exact sharedAddIntoWord_size _ _ _ _
    · exact multiply_size _ _ _ _
    · exact sharedAddIntoWord_size _ _ _ _
    · exact multiply_size _ _ _ _
    · exact sharedSubIntoWord_size _ _ _ _
    · exact sharedSubIntoWord_size _ _ _ _
    · exact multiply_size _ _ _ _
    · exact sharedSubIntoWord_size _ _ _ _
    · rfl
    · rfl
  simp_rw [slots]
  decide

private lemma baseStep_size (frame : CoordinateFrame ctx width length)
    (source destination : Fin length) :
    (frame.runtimeBaseStep (model := model) source destination).size = 4529 := by
  simp only [CoordinateFrame.runtimeBaseStep, Circuit.circuit_seq_size,
    Circuit.forRange_size, double_size, Finset.sum_const, Finset.card_fin, smul_eq_mul]

private lemma bases_size (frame : CoordinateFrame ctx width length)
    (sourceX sourceY : CInputRef ctx (.unsignedWord width))
    (rows : Fin (baseCount + 1) → Fin length) :
    (frame.runtimePrepareBasesAt (model := model) sourceX sourceY rows).size =
      4530 * baseCount + 5 := by
  simp only [CoordinateFrame.runtimePrepareBasesAt, Circuit.circuit_seq_size,
    Circuit.forRange_size, baseStep_size, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  change 1 + 3 + (baseCount + 1 + baseCount * 4529) = _
  omega

private lemma paired_size (frame : Frame ctx width (2 * (baseCount + 1)))
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width)) :
    (pairedFamilies (model := model) frame firstX firstY secondX secondY).size =
      9060 * baseCount + 11 := by
  simp only [pairedFamilies, Circuit.circuit_seq_size, bases_size]
  omega

private lemma callback_size {outer inner : RuntimeCtx model.kind}
    (frame : Frame outer width (2 * (baseCount + 1)))
    (base target : CInputRef outer (PointShape width))
    (cells : Cells inner (scratchShapes width)) (distinct : cells.Distinct)
    (lift : Transport outer inner) (separated : cells.TransportSeparated lift) :
    (callbackBody (model := model) frame base target cells distinct lift separated).size =
      9060 * baseCount + 34 := by
  change 1 + 1 + (1 + 1 + (1 + (subIntoWord (model := model) _ _ _ _).size +
    (pairedFamilies (model := model) _ _ _ _ _).size)) = _
  rw [sharedSubIntoWord_size, paired_size]
  omega

/-- All three actual scratch allocations and every finite arithmetic child are stored. -/
lemma scope_size (frame : Frame ctx width (2 * (baseCount + 1)))
    (base target : CInputRef ctx (PointShape width)) :
    (scope (model := model) frame base target).size = 9060 * baseCount + 37 := by
  have actual := withCells_size ctx (scratchShapes width) (callbackBody frame base target)
    (9060 * baseCount + 34) (callback_size frame base target)
  exact actual.trans (by simp only [scratchShapes, List.length_cons, List.length_nil]; omega)

/-- The paid p/a copies and increment are included in the complete finite program size. -/
lemma prepareFrom_size (frame : Frame ctx width (2 * (baseCount + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) :
    (prepareFrom (model := model) frame modulus coefficient base target).size =
      9060 * baseCount + 43 := by
  have initialization : (frame.initializeFrom (model := model) modulus coefficient).size = 5 := rfl
  rw [prepareFrom, Circuit.circuit_seq_size, initialization, scope_size]
  omega

/-- The ten retained table cells add their actual allocation and sequencing syntax. -/
lemma retainPrepareFrom_size (baseCount : Nat)
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) :
    (retainPrepareFrom (model := model) baseCount modulus coefficient base target).size =
      9060 * baseCount + 65 := by
  rw [retainPrepareFrom, Circuit.circuit_seq_size, RetainedCells.allocate_size, prepareFrom_size]
  simp only [sharedShapes, List.length_cons, List.length_nil]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
