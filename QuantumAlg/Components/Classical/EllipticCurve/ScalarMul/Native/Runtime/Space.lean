/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources

/-!
# Actual live storage of the actual scalar program

Initialization releases its actual three cells before the scalar slots.
Each complete addition likewise releases its internal cells before the next
call. Both space projections include the caller's complete actual context.
Only one initialization or addition workspace is live at a time.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

/-- Only initialization or one complete addition has an active internal scope at a time. -/
def scalarScratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  SpacePool.max (((Add.Native.infinityShapes width).map SpacePool.ofShape).sum)
    (Add.Native.Runtime.additionScratchSpace kind width)

private lemma scalarSelected_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (bit : CInputRef ctx .bit)
    (path : (scalarSelected modulus curveA point accumulator bit).Path) :
    (scalarSelected modulus curveA point accumulator bit).peakResidentSpace path ≤
      Add.Native.Runtime.additionScratchSpace model.kind width + ctx.residentSpace := by
  cases path with
  | inl actual =>
      exact Add.Native.Runtime.addInto_resident_le modulus curveA _ point accumulator actual
  | inr _ =>
      change SpacePool.max ctx.residentSpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact fun axis => Nat.le_add_left _ _

private lemma scalarSlot_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (path : (scalarSlot modulus curveA bits point accumulator
        index).Path) :
    (scalarSlot modulus curveA bits point accumulator index).peakResidentSpace path ≤
      Add.Native.Runtime.additionScratchSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq
    (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator)
      (Add.Native.classifierRead accumulator) accumulator)
    (scalarSelected modulus curveA point accumulator (.vectorGet bits index))
        path).le.trans ?_
  exact SpacePool.max_le (Add.Native.Runtime.addInto_resident_le modulus curveA _ _ accumulator
      path.1)
    (scalarSelected_resident_le modulus curveA point accumulator (.vectorGet bits index) path.2)

/-- Every actual scalar scope is covered with the entire actual resident context. -/
lemma scalarInto_resident_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (path : (scalarInto modulus curveA bits point accumulator).Path) :
    (scalarInto modulus curveA bits point accumulator).peakResidentSpace path ≤
      scalarScratchSpace model.kind width + ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq (Add.Native.infinityInto accumulator)
    (scalarFold modulus curveA bits point accumulator) path).le.trans ?_
  apply SpacePool.max_le
  · exact (Add.Native.infinityInto_resident accumulator path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (Circuit.forRange_resident_le scalarWidth (scalarSlot modulus curveA bits point
      accumulator)
      (Add.Native.Runtime.additionScratchSpace model.kind width + ctx.residentSpace)
      (fun axis => Nat.le_add_left _ _) (scalarSlot_resident_le modulus curveA bits point
          accumulator)
      path.2).trans (add_le_add (SpacePool.le_max_right _ _) le_rfl)

private lemma scalarSelected_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (bit : CInputRef ctx .bit)
    (path : (scalarSelected modulus curveA point accumulator bit).Path) :
    (scalarSelected modulus curveA point accumulator bit).peakAuxiliarySpace path ≤
      Add.Native.Runtime.additionScratchSpace model.kind width + ctx.auxiliarySpace := by
  cases path with
  | inl actual =>
      exact Add.Native.Runtime.addInto_auxiliary_le modulus curveA _ point accumulator actual
  | inr _ =>
      change SpacePool.max ctx.auxiliarySpace 0 ≤ _
      rw [SpacePool.max_zero]
      exact fun axis => Nat.le_add_left _ _

private lemma scalarSlot_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (path : (scalarSlot modulus curveA bits point accumulator
        index).Path) :
    (scalarSlot modulus curveA bits point accumulator index).peakAuxiliarySpace path ≤
      Add.Native.Runtime.additionScratchSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq
    (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator)
      (Add.Native.classifierRead accumulator) accumulator)
    (scalarSelected modulus curveA point accumulator (.vectorGet bits index))
        path).le.trans ?_
  exact SpacePool.max_le (Add.Native.Runtime.addInto_auxiliary_le modulus curveA _ _
      accumulator path.1)
    (scalarSelected_auxiliary_le modulus curveA point accumulator (.vectorGet bits index) path.2)

/-- Every actual scalar scope is covered with the entire actual auxiliary context. -/
lemma scalarInto_auxiliary_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (path : (scalarInto modulus curveA bits point accumulator).Path) :
    (scalarInto modulus curveA bits point accumulator).peakAuxiliarySpace path ≤
      scalarScratchSpace model.kind width + ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq (Add.Native.infinityInto accumulator)
    (scalarFold modulus curveA bits point accumulator) path).le.trans ?_
  apply SpacePool.max_le
  · exact (Add.Native.infinityInto_auxiliary accumulator path.1).trans
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (Circuit.forRange_auxiliary_le scalarWidth (scalarSlot modulus curveA bits point
      accumulator)
      (Add.Native.Runtime.additionScratchSpace model.kind width + ctx.auxiliarySpace)
      (fun axis => Nat.le_add_left _ _) (scalarSlot_auxiliary_le modulus curveA bits point
          accumulator)
      path.2).trans (add_le_add (SpacePool.le_max_right _ _) le_rfl)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
