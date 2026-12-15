/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.Record
import all QuantumAlg.Core.Execution.Instrument.UnitaryRecord

/-! # The paid measured-table restoration keeps its exact real unitary record -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
  {resultWidth lowWidth highRemaining : Nat}
  (frame : UnlookupFrame encoding resultWidth lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (Gate.ClassicalMask.copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits resultWidth)) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord resultWidth))

/-- This tail uses the actual input Store, writes its original parity cells and retains its path. -/
def instrument (environment : (Model (services := services)).Environment) :
    Instrument (restoration frame physical sameWires placement cells distinct measured temporary
      table)
      Unit environment :=
  let law := restorationLaw (services := services) frame physical sameWires placement cells distinct
    measured temporary table
  Instrument.ofUnitaryRecord _ environment law.record (law.operator environment.quantum)
    (law.executes environment)

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedUnlookup
