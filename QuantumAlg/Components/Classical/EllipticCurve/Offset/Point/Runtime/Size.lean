/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native.Size
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input.Size

/-!
# Complete syntax size of actual runtime offset-point preparation

The actual sampler and supplied-input scalar program compose with the paid
unpack. Two private work cells and fresh retained output allocation are included.
Every scalar branch has two fixed arms already counted by the scalar contract.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity : Nat}

private lemma body_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (cells : Cells ctx (shapes width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) :
    (body (model := model) input cells output).size = 1208 * capacity + 34 := by
  change 1 + (OffsetSampler.Native.into (model := model)
    (EllipticCurve.Input.orderRef input) (scalarCell cells)).size +
      (1 + (ScalarMul.Native.Runtime.Input.into (model := model) input
        (Add.Native.classifierRead (scalarCell cells)) (pointCell cells)).size + 1) = _
  rw [OffsetSampler.Native.into_size, ScalarMul.Native.Runtime.Input.into_size]
  omega

/-- Allocating both actual work cells adds two nodes to the complete fixed program. -/
lemma into_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (output : CWriteRef ctx (PointEquality.RawPointShape width)) :
    (into (model := model) input output).size = 1208 * capacity + 36 := by
  have actual := withCells_size ctx (shapes width capacity)
    (fun cells _ transport _ => body (model := model) (transport.liftInput input)
      cells (transport.liftWrite output)) (1208 * capacity + 34)
    (fun cells _ transport _ => body_size _ _ _)
  exact actual.trans (by simp only [shapes, List.length_cons, List.length_nil]; omega)

/-- Fresh retention contributes its allocation and sequence to the complete static count. -/
lemma retained_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity)) :
    (retained (model := model) input).size = 1208 * capacity + 38 := by
  change 1 + 1 + (into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointEquality.RawPointShape width)
      ctx.canonicalFreshKey_fresh) (resultRef ctx width)).size = _
  rw [into_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetPoint.Runtime
