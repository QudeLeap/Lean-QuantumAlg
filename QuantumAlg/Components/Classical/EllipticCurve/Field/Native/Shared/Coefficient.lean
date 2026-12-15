/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Coefficient

/-!
# Total classical coefficient with an actual stored modulus

One paid native word copy reads the original modulus before the widened XGCD
and signed-reduction stages. Four lexical cells retain the original modulus,
gcd and two coefficients. Neither a modulus value nor a curve certificate is
a program-construction parameter. All original raw denominator paths remain.

This is the classical runtime-modulus component needed by complete classical
point addition, small-order scanning and paid table preparation. It does not
change the quantum general-addition domain or the sparse P-256 backend.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- The real source p-word is copied once into the owned original modulus cell. -/
def coefficientModulusCopy (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CoefficientScratch ctx width) :
    ClassicalOp (.unsignedWord (width + 1)) (.unsignedWord (width + 1)) ctx ctx :=
  .wordUnary .copy (width + 1) ctx modulus scratch.modulus

/-- Actual stored-p loading, widened raw engine, and unconditional signed reduction. -/
def coefficientBody (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (scratch : CoefficientScratch ctx width)
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  .seq (BitWord.instruction (execution := model) (coefficientModulusCopy modulus scratch))
    (.seq (NumberTheory.Checked.Native.withWidenedXgcd denominator
      (coefficientRead scratch.modulus) scratch.outputs)
      (NumberTheory.Checked.SignedReduction.Native.withSignedReduction
        (coefficientRead scratch.outputs.rightCoefficient)
        (coefficientRead scratch.modulus) output))

/-- Lexical allocation supplies all scratch; the caller supplies only its real source words. -/
def coefficientIntoWord (denominator : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) : Circuit model ctx ctx :=
  withCells ctx (coefficientShapes width) fun cells _ transport _ =>
    coefficientBody (transport.liftInput denominator) (transport.liftInput modulus)
      (coefficientScratch cells) (transport.liftWrite output)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Field.Native.Shared
