/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Affine
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Generic

/-!
# Classical affine preparation with a stored modulus

Numerator and denominator cells precede the affine arithmetic tail.
The constructor receives storage references for the point operands and
modulus, and allocates the two intermediate words in that order.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}
  {width : Nat}

/-- Real shared-modulus subtractions prepare the actual common affine tail. -/
def genericBody (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (leftX leftY rightX rightY : CInputRef ctx (.unsignedWord width))
    (numerator denominator : CWriteRef ctx (.unsignedWord width))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  .seq (Field.Native.Shared.subIntoWord rightY leftY modulus numerator)
    (.seq (Field.Native.Shared.subIntoWord rightX leftX modulus denominator)
      (affineInto modulus leftX rightX leftY (classifierRead numerator)
        (classifierRead denominator) output))

/-- Original complete point snapshots and two lexical prefix words retain their physical roles. -/
def genericInto (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (left right : CInputRef ctx (PointEquality.RawPointShape width))
    (output : CWriteRef ctx (PointShape width)) : Circuit model ctx ctx :=
  withCells ctx (genericShapes width) fun cells _ transport _ =>
    let leftAt := transport.liftInput left
    let rightAt := transport.liftInput right
    genericBody (transport.liftWrite modulus)
      (.first (.second leftAt)) (.second (.second leftAt))
      (.first (.second rightAt)) (.second (.second rightAt))
      cells.tail.head.ref cells.head.ref (transport.liftWrite output)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.Add.Native.Runtime
