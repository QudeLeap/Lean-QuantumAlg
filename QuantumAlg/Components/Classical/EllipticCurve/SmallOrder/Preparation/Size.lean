/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Classical.Retained.Size
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Size
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime.Preparation.Resources

/-!
# Every stored arm of the actual preparation program

Static size includes the paid small-order prefix, the empty allocation arm,
the full sampler/scalar/table arm, and both control/composition nodes. The
actual order selects execution only; it never selects which syntax is counted.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

omit [BitWord.Selected model] in
/-- The small arm really stores the raw-cell retain and all ten table-cell allocations. -/
lemma blank_size (ctx : RuntimeCtx model.kind) (width baseCount : Nat) :
    (blank (model := model) ctx width baseCount).size = 23 := by
  change 1 + 1 + (RetainedCells.allocate (model := model)
    (OffsetPoint.Runtime.resultCtx ctx width)
    (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))).size = _
  rw [RetainedCells.allocate_size]
  rfl

/-- Both stored children count even when runtime data executes only one arm. -/
lemma selected_size (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CInputRef ctx .bit) :
    (selected (model := model) baseCount input flag).size =
      1208 * capacity + 9060 * baseCount + 128 := by
  change 1 + (blank (model := model) ctx width baseCount).size +
    (OffsetPoint.Runtime.Preparation.code (model := model) baseCount input).size = _
  rw [blank_size, OffsetPoint.Runtime.Preparation.code_size]
  omega

/-- The exact complete finite program includes every paid prefix and stored branch node. -/
lemma code_size (baseCount : Nat)
    (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    (code (model := model) baseCount input).size =
      1216 * capacity + 9060 * baseCount + 797 := by
  change 1 + (Prefix.code (model := model) input).size +
    (selected (model := model) baseCount (Prefix.liftInput capacity input)
      (Cutoff.flagRead (Prefix.flagRef ctx capacity))).size = _
  rw [Prefix.code_size, selected_size]
  omega

/-- The canonical syntax is fixed by its two public capacities, including the tail window. -/
lemma canonicalRun_size (width capacity : Nat) :
    (canonicalRun (model := model) width capacity).code.size =
      1216 * capacity + 9060 * ((capacity + 3) / 16) + 797 :=
  code_size _ _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Preparation
