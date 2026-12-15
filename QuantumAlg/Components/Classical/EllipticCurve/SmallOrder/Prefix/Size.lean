/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Cutoff.Size
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Input.Size

/-!
# Static size of the actual retained small-order prefix

The size includes both retained allocations, their sequential composition,
the complete paid cutoff, both fixed Boolean arms, and the real four-bit
output extension. The runtime order never changes the stored program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix

open Execution

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The complete conditional stores the padded scan, identity, and one branch constructor. -/
lemma selected_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity)) :
    (selected (model := model) input flag output).size = 4 * capacity + 653 := by
  change CWriteRef ctx (.option (.unsignedWord (capacity + 4))) at output
  change 1 + (Scan.Input.into (model := model) input output).size + 1 = _
  rw [Scan.Input.into_padded_size]
  omega

/-- The real decision and complete conditional include their sequential node. -/
lemma body_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (flag : CWriteRef ctx .bit) (output : CWriteRef ctx (outputShape capacity)) :
    (body (model := model) input flag output).size = 8 * capacity + 664 := by
  change 1 + (Cutoff.into (model := model) (EllipticCurve.Input.orderRef input) flag).size +
    (selected (model := model) input flag output).size = _
  rw [Cutoff.into_size, selected_size]
  omega

omit [BitWord.Selected model] in
/-- Two real retained cells require two allocation nodes and their sequential node. -/
lemma allocate_size (ctx : RuntimeCtx model.kind) (capacity : Nat) :
    (allocate (model := model) ctx capacity).size = 3 := rfl

/-- The entire prefix has one capacity-linear size independent of the stored curve and order. -/
lemma code_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    (code (model := model) input).size = 8 * capacity + 668 := by
  change 1 + (allocate (model := model) ctx capacity).size +
    (body (model := model) (liftInput capacity input)
      (flagRef ctx capacity) (resultRef ctx capacity)).size = _
  rw [allocate_size, body_size]
  omega

/-- The actual canonical raw-input run uses the same complete finite syntax. -/
lemma canonicalRun_size (width capacity : Nat) :
    (canonicalRun (model := model) width capacity).code.size = 8 * capacity + 668 :=
  code_size _

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Prefix
