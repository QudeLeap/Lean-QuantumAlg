/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Generic
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Doubling
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Infinity

/-!
# Complete classical point dispatch with stored field inputs

Five cases handle the point operands, including equality, inverses and infinity.
The constructor receives typed references to the modulus, curve coefficient,
point inputs and output. Classical small-order scans and table construction
can use the same dispatch program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- Every original complete classical case has a fixed actual child program. -/
def additionArm (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (classifier : Classifier ctx width)
    (output : CWriteRef ctx (PointShape width)) : Case → Circuit model ctx ctx
  | .leftInfinity => repackRawInto (classifierRead classifier.rightRaw) output
  | .rightInfinity => repackRawInto (classifierRead classifier.leftRaw) output
  | .vertical => infinityInto output
  | .doubling => doublingInto modulus curveA (classifierRead classifier.leftRaw) output
  | .generic => genericInto modulus (classifierRead classifier.leftRaw)
      (classifierRead classifier.rightRaw) output

/-- The actual existing classifier precedes fixed complete classical dispatch. -/
def addInto (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (left right : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  withClassification left right fun classifier transport =>
    dispatch classifier (additionArm (transport.liftWrite modulus)
      (transport.liftInput curveA) classifier (transport.liftWrite output))

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
