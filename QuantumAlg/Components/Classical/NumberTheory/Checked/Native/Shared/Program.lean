/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native

/-!
# Checked modular inverse from an actual stored modulus

One paid word copy loads the caller's modulus into the original private
modulus cell. The existing widened XGCD, gcd-equals-one decision and selected
signed reduction retain their real order and both success and failure paths.
All four private cells are allocated and released by the enclosing program.
-/

namespace QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared

open Execution ClassicalWorkspace XGCD.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {width : Nat}

/-- Copy the actual caller word into the owned widened-modulus destination. -/
def modulusCopy (source : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1))) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx source modulus

/-- Paid copying precedes raw XGCD and its actual gcd-controlled coefficient branch. -/
def checkedInverseBody (denominator : CInputRef ctx (.unsignedWord width))
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (outputs : RawOutputs ctx (width + 1))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (modulusCopy source modulus))
    (.seq (withWidenedXgcd (model := model) denominator (decisionRead modulus) outputs)
      (checkedCoefficientSelection (model := model) (decisionRead outputs.gcd)
        (decisionRead outputs.rightCoefficient) (decisionRead modulus) success inverse))

/-- Four real lexical cells isolate both source reads and the two caller results. -/
def withCheckedInverse (denominator : CInputRef ctx (.unsignedWord width))
    (source : CInputRef ctx (.unsignedWord (width + 1)))
    (success : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  withCells ctx (checkedInverseShapes width) fun cells _ transport _ =>
    checkedInverseBody (model := model) (transport.liftInput denominator)
      (transport.liftInput source) (checkedModulusCell cells) (checkedRawOutputs cells)
      (transport.liftWrite success) (transport.liftWrite inverse)

end

end QuantumAlg.ClassicalRoutines.NumberTheory.Checked.Native.Shared
