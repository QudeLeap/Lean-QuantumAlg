/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Affine
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Coefficient
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub
import all QuantumAlg.Components.Classical.Modular.NativePower.Placement

/-!
# Affine classical arithmetic with stored field parameters

All nine arithmetic positions read the shared modulus word. The constructor
receives a typed modulus reference, and the lexical scope allocates a false
tag followed by eight arithmetic words.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace Modular.NativePower

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- The same fixed arithmetic tail reads the actual p-word at each native operation. -/
def affineStage (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Fin 9 → Circuit model ctx ctx :=
  ![Field.Native.Shared.coefficientIntoWord denominator (classifierRead modulus)
      scratch.coefficient,
    scopedMultiply numerator (classifierRead scratch.coefficient)
      (classifierRead modulus) scratch.slope,
    scopedMultiply (classifierRead scratch.slope) (classifierRead scratch.slope)
      (classifierRead modulus) scratch.slopeSquared,
    Field.Native.Shared.subIntoWord (classifierRead scratch.slopeSquared) leftX modulus
      scratch.xPartial,
    Field.Native.Shared.subIntoWord (classifierRead scratch.xPartial) rightX modulus
      scratch.xOutput,
    Field.Native.Shared.subIntoWord leftX (classifierRead scratch.xOutput) modulus
      scratch.xDifference,
    scopedMultiply (classifierRead scratch.slope) (classifierRead scratch.xDifference)
      (classifierRead modulus) scratch.yProduct,
    Field.Native.Shared.subIntoWord (classifierRead scratch.yProduct) leftY modulus
      scratch.yOutput,
    repackRawInto (.product (classifierRead scratch.tag)
      (.product (classifierRead scratch.xOutput) (classifierRead scratch.yOutput))) output]

/-- Every stored arithmetic child occurs in its original fixed chronological position. -/
def affineBody (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (scratch : AffineScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Circuit model ctx ctx :=
  Circuit.forRange 9 (affineStage modulus leftX rightX leftY numerator denominator scratch output)

/-- Actual lexical allocation supplies the complete tail scratch and its initialized tag. -/
def affineInto (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX rightX leftY numerator denominator : CInputRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  withCells ctx (affineShapes width) fun cells _ transport _ =>
    affineBody (transport.liftWrite modulus) (transport.liftInput leftX)
      (transport.liftInput rightX) (transport.liftInput leftY) (transport.liftInput numerator)
      (transport.liftInput denominator) (affineScratch cells) (transport.liftWrite output)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
