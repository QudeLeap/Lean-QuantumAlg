/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Size

/-!
# Static size of the complete runtime scalar program

Each public scalar position stores its doubling, the selected addition and
identity alternative, the bit branch, and its sequence nodes. The literal
finite fold has capacity-linear syntax, independent of the stored scalar.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

/-- The fixed Boolean branch stores both the full addition and identity. -/
lemma scalarSelected_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (bit : CInputRef ctx .bit)
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width)) :
    (scalarSelected (model := model) modulus curveA point accumulator bit).size = 601 := by
  change 1 + (Add.Native.Runtime.addInto (model := model) modulus curveA
    (Add.Native.classifierRead accumulator) point accumulator).size + 1 = _
  rw [Add.Native.Runtime.runtimeAddInto_size]

/-- A doubled scalar slot stores both complete additions and its actual branch. -/
lemma scalarSlot_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) :
    (scalarSlot (model := model) modulus curveA bits point accumulator index).size = 1201 := by
  change 1 + (Add.Native.Runtime.addInto (model := model) modulus curveA
      (Add.Native.classifierRead accumulator) (Add.Native.classifierRead accumulator)
      accumulator).size +
    (scalarSelected (model := model) modulus curveA point accumulator
      (.vectorGet bits index)).size = _
  rw [Add.Native.Runtime.runtimeAddInto_size, scalarSelected_size]

omit [BitWord.Selected model] in
private lemma forRange_size {count : Nat}
    (body : Fin count → Circuit model ctx ctx) (each : ∀ index, (body index).size = 1201) :
    (Circuit.forRange count body).size = 1202 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      change 1 + (body 0).size + (Circuit.forRange count (fun index => body index.succ)).size = _
      rw [each 0, ih _ (fun index => each index.succ)]
      omega

/-- Initialization and every actually stored indexed body have one capacity-linear size. -/
lemma scalarInto_size (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width)) :
    (scalarInto (model := model) modulus curveA bits point accumulator).size =
      1202 * scalarWidth + 8 := by
  change 1 + 6 + (Circuit.forRange scalarWidth
    (scalarSlot (model := model) modulus curveA bits point accumulator)).size = _
  rw [forRange_size _ (scalarSlot_size modulus curveA bits point accumulator)]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
