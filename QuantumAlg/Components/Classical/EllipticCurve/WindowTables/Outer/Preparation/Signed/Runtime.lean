/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Signed.Program
import all QuantumAlg.Components.Classical.EllipticCurve.Field.Native.Shared.Sub
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Preparation.Unpack.Record

/-!
# Signed finite base preparation from actual stored parameters

The runtime program receives only existing storage references and public row
capacities. Paid copies load the caller's p and a. Signed-Y subtraction reads
that same stored p, and both complete base families run the existing real
stored-modulus arithmetic. No field specification or numerical witness selects
an instruction. Every scratch cell is allocated and released by the program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime

open Execution ClassicalWorkspace

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width baseCount : Nat}

/-- Both complete finite families use real seed writes and stored-modulus doubling loops. -/
def pairedFamilies (frame : Frame ctx width (2 * (baseCount + 1)))
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width)) :
    Circuit model ctx ctx :=
  .seq (frame.coordinates.runtimePrepareBasesAt firstX firstY (@firstBaseRows baseCount))
    (frame.coordinates.runtimePrepareBasesAt secondX secondY (@secondBaseRows baseCount))

/-- Erasing the unused proof-side specification leaves the original finite-family syntax intact. -/
lemma pairedFamilies_eq (frame : Frame ctx width (2 * (baseCount + 1)))
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (firstX firstY secondX secondY : CInputRef ctx (.unsignedWord width)) :
    frame.preparePairedFamilies (model := model) spec firstX firstY secondX secondY =
      pairedFamilies frame firstX firstY secondX secondY := rfl

/-- Negative-Y arithmetic shares the same copied runtime modulus as both base families. -/
def tail (frame : Frame ctx width (2 * (baseCount + 1))) (scratch : Scratch ctx width) :
    Circuit model ctx ctx :=
  .seq (Field.Native.Shared.subIntoWord (.storage frame.zero.toCStorageRef)
      (rawY scratch.rawTarget) frame.modulus scratch.signedY)
    (pairedFamilies frame (rawX scratch.rawBase) (rawY scratch.rawBase)
      (rawX scratch.rawTarget) (.storage scratch.signedY.toCStorageRef))

/-- Two paid unpacks feed the same runtime subtraction and actual finite table loops. -/
def callbackBody {outer inner : RuntimeCtx model.kind}
    (frame : Frame outer width (2 * (baseCount + 1)))
    (base target : CInputRef outer (PointShape width))
    (cells : Cells inner (scratchShapes width)) (_distinct : cells.Distinct)
    (lift : Transport outer inner) (_separated : cells.TransportSeparated lift) :
    Circuit model inner inner :=
  twoUnpackThen (lift.liftInput base) (lift.liftInput target)
    (scratchOfCells cells).rawBase (scratchOfCells cells).rawTarget
    (tail (frame.transport lift) (scratchOfCells cells))

/-- Actual lexical allocation encloses every unpacked point and signed-coordinate temporary. -/
def scope (frame : Frame ctx width (2 * (baseCount + 1)))
    (base target : CInputRef ctx (PointShape width)) : Circuit model ctx ctx :=
  withCells ctx (scratchShapes width) (callbackBody frame base target)

/-- Real p/a copies precede signed preparation with no specification argument in executable code. -/
def prepareFrom (frame : Frame ctx width (2 * (baseCount + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (coefficient : CInputRef ctx (.unsignedWord width))
    (base target : CInputRef ctx (PointShape width)) : Circuit model ctx ctx :=
  .seq (frame.initializeFrom modulus coefficient) (scope frame base target)

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.WindowTables.Outer.Preparation.Signed.Runtime
