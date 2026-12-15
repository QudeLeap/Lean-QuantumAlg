/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Construction

/-!
# Native target preparation from the actual stored modulus and sampled generator

Only word widths and physical references determine this program. The public
exponent is formed by two real extended-word operations, followed by the
existing native modular-power program. No value of the modulus, generator,
exponent or target selects code. The original RSA domain supplies the
greater-than-one modulus used by the modular-power correctness API.
-/

namespace QuantumAlg.ClassicalRoutines.Modular.NativePower.Target

noncomputable section

variable {model : ExecutionModel}
  {ctx : RuntimeCtx model.kind} (rawWidth width : Nat)

/-- Materialize the sampled generator at the actual arithmetic word width. -/
def resizedBase (raw : CInputRef ctx (.unsignedWord rawWidth))
    (output : CWriteRef ctx (.unsignedWord width)) :=
  ClassicalOp.wordResize rawWidth width ctx raw output

/-- Pay for the nominal canonical-residue conversion of the actual resized word. -/
def canonicalBase (raw : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (.canonicalResidue width)) :=
  ClassicalOp.packCanonicalResidue width ctx raw output

/-- The first exponent operation subtracts one from the actual extended modulus word. -/
def subtractOne (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord (width + 1))) :=
  ClassicalOp.wordUnary .decrement (width + 1) ctx modulus output

/-- The second exponent operation forms the actual floor division by two. -/
def halveExponent (output : CWriteRef ctx (.unsignedWord (width + 1))) :=
  ClassicalOp.wordUnary .shiftRight (width + 1) ctx
    (.storage output.toCStorageRef) output

variable [BitWord.Selected model]

/-- The real paid preparation of the target, before the same-bank quantum members. -/
def code (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (sampled : CInputRef ctx (.unsignedWord rawWidth))
    (resized : CWriteRef ctx (.unsignedWord width))
    (canonical : CWriteRef ctx (.canonicalResidue width))
    (exponent : CWriteRef ctx (.unsignedWord (width + 1)))
    (target : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  (BitWord.instruction (execution := model)
    (resizedBase (model := model) rawWidth width sampled resized)).seq
    ((BitWord.instruction (execution := model)
      (canonicalBase (model := model) width (.storage resized.toCStorageRef) canonical)).seq
      ((BitWord.instruction (execution := model)
        (subtractOne (model := model) width modulus exponent)).seq
        ((BitWord.instruction (execution := model)
          (halveExponent (model := model) width exponent)).seq
          (Runtime.into (model := model) modulus (.storage canonical.toCStorageRef)
            (.storage exponent.toCStorageRef) target))))

end

end QuantumAlg.ClassicalRoutines.Modular.NativePower.Target
