/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native
import all QuantumAlg.Components.Classical.TerminalDecode.Size
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Size

/-!
# Static size of the paid stored-order offset sampler

The syntax contains the actual random leaf, its unit workspace, the complete
fixed-arm terminal decoder and six native arithmetic leaves. The count includes
every sequence and all four lexical work cells, independently of sampled values.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma suffix_size (cells : Cells ctx (shapes width))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (suffix (model := model) cells output).size = 6 * width + 9 := by
  change 1 + (TerminalDecode.into (model := model) .bigEndian
    (readCell (sampleCell cells)) (decodedCell cells)).size + 7 = _
  rw [TerminalDecode.into_size]
  omega

private lemma body_size (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width)) :
    (body (model := model) order cells output).size = 6 * width + 16 := by
  change 1 + 3 + (1 + 2 + (suffix (model := model) cells output).size) = _
  rw [suffix_size]
  omega

/-- Every actual constructor in the allocated sampler has a linear static-size bound. -/
lemma into_size (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) :
    (into (model := model) order output).size = 6 * width + 20 := by
  have actual := withCells_size ctx (shapes width)
    (fun cells _ transport _ => body (model := model) (transport.liftInput order)
      cells (transport.liftWrite output)) (6 * width + 16)
    (fun cells _ transport _ => body_size _ _ _)
  exact actual.trans (by simp only [shapes, List.length_cons, List.length_nil]; omega)

/-- Retaining the actual output adds its allocation node and its sequence node. -/
lemma retained_size (order : CInputRef ctx (.unsignedWord (width + 1)))
    (key : StorageKey) (fresh : key ∉ ctx.keys) :
    (retained (model := model) order key fresh).size = 6 * width + 22 := by
  change 1 + 1 + (into (model := model)
    (order.underRetained key (.unsignedWord width) fresh)
    (CWriteRef.retainedHead ctx key (.unsignedWord width) fresh)).size = _
  rw [into_size]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
