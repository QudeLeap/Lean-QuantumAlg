/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Coordinates.Bases.Rows
import all QuantumAlg.Components.Classical.ConstantWord.Circuit

/-! # The original paid constants and retained paired base rows -/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular

noncomputable section

namespace Frame

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width rowCount baseCount : Nat}

/-- Actual loaders for the public modulus/coefficient and the initially zero one-cell. -/
def initializeConstants (frame : Frame ctx width rowCount)
    (spec : ModulusSpec width) (coefficient : Nat) : Circuit model ctx ctx :=
  .seq (ConstantWord.circuit frame.modulus spec.modulus)
    (.seq (ConstantWord.circuit frame.curveA coefficient)
      (BitWord.instruction (ConstantWord.incrementOp frame.one)))

/-- Both actual finite base loops fill their disjoint halves of the same X/Y arrays. -/
def preparePairedFamilies (frame : Frame ctx width (2 * (baseCount + 1)))
    (spec : ModulusSpec width)
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  .seq (frame.coordinates.prepareBasesAt spec firstX firstY (@firstBaseRows baseCount))
    (frame.coordinates.prepareBasesAt spec secondX secondY (@secondBaseRows baseCount))

/-- The original thirty-four rows are the exact sixteen-step specialization. -/
def preparePairedBases (frame : Frame ctx width 34) (spec : ModulusSpec width)
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  frame.preparePairedFamilies (baseCount := 16) spec firstX firstY secondX secondY

end Frame

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer
