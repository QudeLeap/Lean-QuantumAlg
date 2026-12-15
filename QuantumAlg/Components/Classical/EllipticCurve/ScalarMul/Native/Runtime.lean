/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete
import all QuantumAlg.Core.Execution.Classical.Composition.Range

/-!
# Scalar multiplication from stored modulus and coefficient words

Every declared scalar slot first doubles the accumulator and then selects
addition with the stored base point using its actual most-significant-first
bit. Both additions use the same complete runtime arithmetic. The program
contains only capacities and storage references; mathematical curve data
appear solely in its semantic theorems.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

/-- A stored bit selects between the fixed complete addition and identity circuits. -/
def scalarSelected (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (point : CInputRef ctx (PointShape width))
    (accumulator : CWriteRef ctx (PointShape width)) (bit : CInputRef ctx .bit) :
    Circuit model ctx ctx :=
  .ifBit bit
    (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator) point
      accumulator)
    (.id ctx)

/-- Each original slot doubles first, then reads its actual indexed most-significant-first bit. -/
def scalarSlot (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) : Circuit model ctx ctx :=
  .seq (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator)
    (Add.Native.classifierRead accumulator) accumulator)
    (scalarSelected modulus curveA point accumulator (.vectorGet bits index))

/-- Every declared scalar slot runs once in its original increasing finite-index order. -/
def scalarFold (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width)) :
    Circuit model ctx ctx :=
  Circuit.forRange scalarWidth (scalarSlot modulus curveA bits point accumulator)

/-- The actual infinity constructor precedes the complete original scalar fold. -/
def scalarInto (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width)) :
    Circuit model ctx ctx :=
  .seq (Add.Native.infinityInto accumulator) (scalarFold modulus curveA bits point accumulator)


end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
