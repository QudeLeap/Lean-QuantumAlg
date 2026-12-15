/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Program
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Raw.Size
import all QuantumAlg.Components.Classical.NumberTheory.Checked.SignedReduction.Native.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-! # Static size of the unchanged paid stored-modulus checked inverse

Both status branches and all original XGCD and signed-reduction scopes are stored.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
open Execution ClassicalWorkspace ClassicalRoutines.NumberTheory.Checked.Native
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ClassicalRoutines.NumberTheory.XGCD.Native
noncomputable section
variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Both gcd-status arms retain their complete stored syntax. -/
lemma checkedSelection_size (gcd : CInputRef ctx (.unsignedWord (width + 1)))
    (raw : CInputRef ctx (.unsignedWord (signedWidth width)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width)) :
    (checkedCoefficientSelection (model := model) gcd raw modulus status inverse).size = 44 := by
  change 1 + 4 +
    (1 + (SignedReduction.Native.withSignedReduction (model := model) raw modulus
      inverse).size + 1) = _
  rw [SignedReduction.Native.withSignedReduction_size]

/-- The paid modulus copy precedes the unchanged raw and selection programs. -/
lemma checkedInverseBody_size (coefficient : CInputRef ctx (.unsignedWord width))
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width)) :
    (Shared.checkedInverseBody (model := model) coefficient source modulus outputs status
      inverse).size
      = 110 := by
  change 1 + 1 + (1 + (withWidenedXgcd (model := model) coefficient
    (decisionRead modulus) outputs).size +
    (checkedCoefficientSelection (model := model) (decisionRead outputs.gcd)
      (decisionRead outputs.rightCoefficient) (decisionRead modulus) status inverse).size) = _
  rw [withWidenedXgcd_size, checkedSelection_size]

/-- Four lexical scopes retain all producer phases and both result branches. -/
lemma withCheckedInverse_size (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width)) :
    (Shared.withCheckedInverse (model := model) coefficient modulus status inverse).size = 114 := by
  exact withCells_size ctx (checkedInverseShapes width)
    (fun cells _ transport _ => Shared.checkedInverseBody (model := model)
      (transport.liftInput coefficient) (transport.liftInput modulus)
      (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite status) (transport.liftWrite inverse))
    110 (fun cells _ transport _ => checkedInverseBody_size (transport.liftInput coefficient)
      (transport.liftInput modulus) (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite status) (transport.liftWrite inverse))

end
end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
