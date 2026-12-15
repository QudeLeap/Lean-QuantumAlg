/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Lookup.Time
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space
import all QuantumAlg.Core.Execution.Composition.Resources

/-! # Reuse one real scratch bank across all original borrowed-table rows -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup

open Execution Execution.ClassicalWorkspace

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {addressWidth wordWidth : Nat}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  (source : CInputRef ctx (.fixedVector (2 ^ (addressWidth + 1)) (.unsignedWord wordWidth)))
  (frame : SelectorFrame encoding addressWidth) (target : LookupTarget frame wordWidth)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : Gate.ClassicalMask.OwnedTarget ctx wordWidth) (height : Nat)

private def scopedBody {inner : RuntimeCtx .quantum}
    (cells : Cells inner (Gate.ClassicalMask.copyShapes wordWidth)) (distinct : cells.Distinct)
    (transport : Transport ctx inner) (_separated : cells.TransportSeparated transport)
    (same : ctx.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner) :
    Circuit (Model (oracles := oracles) (services := services)) inner inner :=
  .embed (ContextEmbedding.identity inner)
    (code (transport.liftInput source) frame target physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (placement.underPrefix extension) cells distinct height)

/-- Allocate one bit per target position and release the entire bank after the lookup. -/
def scopedCode : Circuit (Model (oracles := oracles) (services := services)) ctx ctx :=
  withCellsWithQuantumWires (model := Model (oracles := oracles) (services := services))
    ctx (Gate.ClassicalMask.copyShapes wordWidth)
    (scopedBody source frame target physical sameWires placement height)

/-- The actual allocation and release do not append any quantum time. -/
lemma scopedCode_quantumTime_le
    (path : (scopedCode (oracles := oracles) (services := services)
      source frame target physical sameWires placement height).Path) :
    (scopedCode source frame target physical sameWires placement height).quantumTime path ≤
      2 + 10 * (2 ^ addressWidth - 1) + 2 * 2 ^ addressWidth * (2 * height + 1) := by
  exact withCellsWithQuantumWiresFrom_depth_le
    (model := Model (oracles := oracles) (services := services)) (transport := Transport.id ctx)
      (same := rfl) (shapes := Gate.ClassicalMask.copyShapes wordWidth)
    (body := scopedBody source frame target physical sameWires placement height)
    Resource.Event.quantumDuration _
    (fun cells distinct transport _ same extension selected =>
      code_quantumTime_le (transport.liftInput source) frame target physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placement.underPrefix extension) cells distinct height selected)
    path

/-- The complete scratch bank is charged once and keeps every original resident resource. -/
lemma scopedCode_peakResidentSpace_le
    (path : (scopedCode (oracles := oracles) (services := services)
      source frame target physical sameWires placement height).Path) :
    (scopedCode source frame target physical sameWires placement height).peakResidentSpace path ≤
      ((Gate.ClassicalMask.copyShapes wordWidth).map
        (SpacePool.ofShape (kind := .quantum))).sum + ctx.residentSpace := by
  have bound := withCellsWithQuantumWiresFrom_resident_le
    (model := Model (oracles := oracles) (services := services)) (Transport.id ctx) rfl
    (Gate.ClassicalMask.copyShapes wordWidth)
    (scopedBody source frame target physical sameWires placement height) 0
    (by
      intro inner cells distinct transport separated same extension selected
      let placed := code (oracles := oracles) (services := services)
        (transport.liftInput source) frame target physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (placement.underPrefix extension) cells distinct height
      have peak := Circuit.peakResidentSpace_embed (allowAllocation := true)
        (ContextEmbedding.identity inner) placed selected
      exact peak.le.trans_eq (zero_add _).symm) path
  exact bound.trans_eq (by rw [add_zero])

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.FixedLookup
