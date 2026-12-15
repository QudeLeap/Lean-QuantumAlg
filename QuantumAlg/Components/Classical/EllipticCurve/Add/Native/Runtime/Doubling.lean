/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Doubling
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Add

/-!
# Classical doubling with stored modulus and curve coefficient

The coefficient slot receives a paid copy from the coefficient word.
Products and reductions read the shared modulus word. Both parameters are
runtime operands of this classical point-doubling program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace Modular.NativePower

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- Every arithmetic and input-copy instruction retains its original chronological role. -/
def doublingStage (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Fin 7 → Circuit model ctx ctx :=
  ![scopedMultiply pointX pointX (classifierRead modulus) scratch.xSquared,
    Field.Native.Shared.addIntoWord (classifierRead scratch.xSquared)
      (classifierRead scratch.xSquared) (classifierRead modulus) scratch.doubledXSquared,
    Field.Native.Shared.addIntoWord (classifierRead scratch.doubledXSquared)
      (classifierRead scratch.xSquared) (classifierRead modulus) scratch.tripledXSquared,
    BitWord.instruction (execution := model) (.wordUnary .copy width ctx curveA scratch.a),
    Field.Native.Shared.addIntoWord (classifierRead scratch.tripledXSquared)
      (classifierRead scratch.a) (classifierRead modulus) scratch.numerator,
    Field.Native.Shared.addIntoWord pointY pointY (classifierRead modulus) scratch.denominator,
    affineInto modulus pointX pointX pointY (classifierRead scratch.numerator)
      (classifierRead scratch.denominator) output]

/-- The fixed seven-child fold carries no runtime field data in its syntax constructor. -/
def doublingBody (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA pointX pointY : CInputRef ctx (.unsignedWord width))
    (scratch : DoublingScratch ctx width) (output : CWriteRef ctx (PointShape width)) :
    Circuit model ctx ctx :=
  Circuit.forRange 7 (doublingStage modulus curveA pointX pointY scratch output)

/-- All six original prefix cells are actually allocated before the shared tail. -/
def doublingInto (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  withCells ctx (doublingShapes width) fun cells _ transport _ =>
    let pointAt := transport.liftInput point
    doublingBody (transport.liftWrite modulus) (transport.liftInput curveA)
      (.first (.second pointAt)) (.second (.second pointAt))
      (doublingScratch cells) (transport.liftWrite output)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
