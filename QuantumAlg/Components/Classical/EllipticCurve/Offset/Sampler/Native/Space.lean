/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Components.Classical.Model.BitWord.Random.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Space

/-!
# Complete live space of stored-order sampling

All four private cells remain live through the decoder and arithmetic. The
random operation adds only a zero-bit unit cell. Resident and auxiliary bounds
retain every caller cell and every original quantum system throughout execution.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution ClassicalWorkspace

noncomputable section

/-- The actual bits, decoded word, work word and divisor coexist during sampling. -/
def scratchSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((shapes width).map SpacePool.ofShape).sum

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma suffix_resident_le (cells : Cells ctx (shapes width))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (suffix (model := model) cells output).Path) :
    (suffix (model := model) cells output).peakResidentSpace path ≤ ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact TerminalDecode.terminalDecode_intoFromBitRefs_resident_le .bigEndian
      (fun index => .bitsGet (readCell (sampleCell cells)) index) (decodedCell cells) path.1
  · refine (Circuit.peakResidentSpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (Circuit.peakResidentSpace_classical _ path.2.1).le
    · refine (Circuit.peakResidentSpace_seq _ _ path.2.2).le.trans (SpacePool.max_le ?_ ?_)
      · exact (Circuit.peakResidentSpace_classical _ path.2.2.1).le
      · exact (Circuit.peakResidentSpace_seq _ _ path.2.2.2).le.trans
          (SpacePool.max_le (Circuit.peakResidentSpace_classical _ path.2.2.2.1).le
            (Circuit.peakResidentSpace_classical _ path.2.2.2.2).le)

private lemma suffix_auxiliary_le (cells : Cells ctx (shapes width))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (suffix (model := model) cells output).Path) :
    (suffix (model := model) cells output).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact TerminalDecode.terminalDecode_intoFromBitRefs_auxiliary_le .bigEndian
      (fun index => .bitsGet (readCell (sampleCell cells)) index) (decodedCell cells) path.1
  · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans (SpacePool.max_le ?_ ?_)
    · exact (Circuit.peakAuxiliarySpace_classical _ path.2.1).le
    · refine (Circuit.peakAuxiliarySpace_seq _ _ path.2.2).le.trans (SpacePool.max_le ?_ ?_)
      · exact (Circuit.peakAuxiliarySpace_classical _ path.2.2.1).le
      · exact (Circuit.peakAuxiliarySpace_seq _ _ path.2.2.2).le.trans
          (SpacePool.max_le (Circuit.peakAuxiliarySpace_classical _ path.2.2.2.1).le
            (Circuit.peakAuxiliarySpace_classical _ path.2.2.2.2).le)

/-- The body has no extra resident bits beyond its explicitly supplied live cells. -/
lemma body_resident_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width))
    (path : (body (model := model) order cells output).Path) :
    (body (model := model) order cells output).peakResidentSpace path ≤ ctx.residentSpace := by
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakResidentSpace_seq _ _ path.1).le.trans
      (SpacePool.max_le (Circuit.peakResidentSpace_classical _ path.1.1).le
        (Circuit.peakResidentSpace_classical _ path.1.2).le)
  · exact (Circuit.peakResidentSpace_seq _ _ path.2).le.trans
      (SpacePool.max_le (BitWord.Random.randomCode_peakResidentSpace _ path.2.1).le
        (suffix_resident_le cells output path.2.2))

/-- The same complete live-cell contract holds for auxiliary storage roles. -/
lemma body_auxiliary_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width))
    (path : (body (model := model) order cells output).Path) :
    (body (model := model) order cells output).peakAuxiliarySpace path ≤ ctx.auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (Circuit.peakAuxiliarySpace_seq _ _ path.1).le.trans
      (SpacePool.max_le (Circuit.peakAuxiliarySpace_classical _ path.1.1).le
        (Circuit.peakAuxiliarySpace_classical _ path.1.2).le)
  · exact (Circuit.peakAuxiliarySpace_seq _ _ path.2).le.trans
      (SpacePool.max_le (BitWord.Random.randomCode_peakAuxiliarySpace _ path.2.1).le
        (suffix_auxiliary_le cells output path.2.2))

/-- The actual resident peak includes all four work cells and the complete original caller. -/
lemma into_resident_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) order output).Path) :
    (into (model := model) order output).peakResidentSpace path ≤
      scratchSpace model.kind width + ctx.residentSpace := by
  simpa only [add_zero, into, withCells, scratchSpace] using
    withCellsFrom_resident_le (Transport.id ctx) (shapes width)
      (fun cells _ transport _ => body (model := model) (transport.liftInput order)
        cells (transport.liftWrite output)) 0
      (by
        intro inner cells distinct transport separated selected
        simpa only [zero_add] using body_resident_le
          (transport.liftInput order) cells (transport.liftWrite output) selected) path

/-- The complete allocated sampler retains all four private cells in its auxiliary peak. -/
lemma into_auxiliary_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) order output).Path) :
    (into (model := model) order output).peakAuxiliarySpace path ≤
      scratchSpace model.kind width + ctx.auxiliarySpace := by
  simpa only [add_zero, into, withCells, scratchSpace] using
    withCellsFrom_auxiliary_le (Transport.id ctx) (shapes width)
      (fun cells _ transport _ => body (model := model) (transport.liftInput order)
        cells (transport.liftWrite output)) 0
      (by
        intro inner cells distinct transport separated selected
        simpa only [zero_add] using body_auxiliary_le
          (transport.liftInput order) cells (transport.liftWrite output) selected) path

omit [BitWord.Selected model] in
/-- The actual work shapes contain exactly four widths plus two widening bits. -/
lemma scratch_classicalBits : (scratchSpace model.kind width) .classicalBits = 4 * width + 2 := by
  simp [scratchSpace, shapes, SpacePool.ofShape, CShape.bitWidth]
  omega

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
