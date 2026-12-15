/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw.Size
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Static size of the stored-modulus coefficient program

One modulus copy precedes the widened raw engine and signed reduction. Their
complete syntax, two sequence nodes and four persistent cells are counted.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open NumberTheory.Checked.Native NumberTheory.Checked.SignedReduction.Native
open Execution.ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The modulus copy, both arithmetic subprograms and their sequence nodes are stored. -/
lemma sharedCoefficientBody_size (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width)) :
    (coefficientBody (model := model) denominator modulus scratch output).size = 103 := by
  change 1 + 1 + (1 + (withWidenedXgcd (model := model) _ _ _).size +
    (withSignedReduction (model := model) _ _ _).size) = _
  rw [withWidenedXgcd_size, withSignedReduction_size]

/-- All four lexical cells contribute to the complete stored coefficient syntax. -/
lemma sharedCoefficientIntoWord_size (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (coefficientIntoWord (model := model) denominator modulus output).size = 107 := by
  exact withCells_size ctx (coefficientShapes width)
    (fun cells _ transport _ => coefficientBody (model := model)
      (transport.liftInput denominator) (transport.liftInput modulus) (coefficientScratch cells)
      (transport.liftWrite output))
    103 (fun cells _ transport _ => sharedCoefficientBody_size
      (transport.liftInput denominator) (transport.liftInput modulus) (coefficientScratch cells)
      (transport.liftWrite output))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
