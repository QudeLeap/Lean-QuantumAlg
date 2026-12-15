/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Input
import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Complete syntax size of supplied-input scalar multiplication

The real modulus allocation, copy and sequence add three nodes to the scalar
fold. Fresh point retention adds its own node and its actual sequence.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity scalarWidth : Nat}

private lemma body_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width)) :
    (body (model := model) input modulus scalar output).size = 1202 * scalarWidth + 10 := by
  change 1 + 1 + (Runtime.scalarInto (model := model) modulus
    (EllipticCurve.Input.coefficientARef input) (scalarBits scalar)
    (EllipticCurve.Input.generatorRef input) output).size = _
  rw [Runtime.scalarInto_size]
  omega

/-- The actual lexical adapter counts all three nodes above the complete scalar syntax. -/
lemma into_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth))
    (output : CWriteRef ctx (PointShape width)) :
    (into (model := model) input scalar output).size = 1202 * scalarWidth + 11 := by
  have actual := withCells_size ctx (modulusShapes width)
    (fun cells _ transport _ => body (model := model) (transport.liftInput input)
      cells.head.ref (transport.liftInput scalar) (transport.liftWrite output))
    (1202 * scalarWidth + 10)
    (fun cells _ transport _ => body_size _ _ _ _)
  exact actual.trans (by simp only [modulusShapes, List.length_cons, List.length_nil]; omega)

/-- The closed fresh-result program includes both real allocation and sequence nodes. -/
lemma retained_size (input : CInputRef ctx (EllipticCurve.Input.shape width capacity))
    (scalar : CInputRef ctx (.unsignedWord scalarWidth)) :
    (retained (model := model) input scalar).size = 1202 * scalarWidth + 13 := by
  change 1 + 1 + (into (model := model)
    (input.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (scalar.underRetained ctx.canonicalFreshKey (PointShape width) ctx.canonicalFreshKey_fresh)
    (resultRef ctx width)).size = _
  rw [into_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime.Input
