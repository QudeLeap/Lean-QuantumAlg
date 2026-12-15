/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Scoped
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Events
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Trace
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Resources

/-! # Closed operation labels for the complete paid restoration -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase

open Execution ClassicalWorkspace Gate.ClassicalMask RuntimeParity.Word

noncomputable section

variable {extra : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum}
  {lowWidth highRemaining : Nat} {services : ClassicalOracleModel}
  (frame : UnlookupFrame encoding (extra + 3) lowWidth highRemaining)
  (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (placement : OwnedTarget ctx (2 ^ lowWidth))
  (cells : Cells ctx (copyShapes (2 ^ lowWidth))) (distinct : cells.Distinct)
  (measured : CInputRef ctx (.bits (extra + 3))) (temporary : CWriteRef ctx .bit)
  (table : Bool → Fin (2 ^ highRemaining) → Fin (2 ^ lowWidth) →
    CInputRef ctx (.unsignedWord (extra + 3)))

def preparationPool (extra : Nat) (services : ClassicalOracleModel) :
    ResourcePool (Model .empty services) :=
  ClassicalRoutines.TerminalDecode.envelope (extra + 3) +
    ResourcePool.ofList (Workspace.seedTrace services (List.finRange (passes extra)))

def scopePool (extra : Nat) (services : ClassicalOracleModel) (lowWidth highRemaining : Nat) :
    ResourcePool (Model .empty services) :=
  preparationPool extra services + restorationEnvelope extra services lowWidth highRemaining

private lemma seq_le {inner : RuntimeCtx .quantum}
    (first second : Circuit (Model .empty services) inner inner)
    (path : (first.seq second).Path) {left right : ResourcePool (Model .empty services)}
    (head : first.resourcePool path.1 ≤ left) (tail : second.resourcePool path.2 ≤ right) :
    (first.seq second).resourcePool path ≤ left + right := by
  change ResourcePool.ofList (_ ++ _) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add head tail

attribute [local irreducible] Circuit.resourcePool

private lemma preparation_pool_le {inner : RuntimeCtx .quantum}
    (scratch : Cells inner (Workspace.shapes extra)) (source : CInputRef inner (.bits (extra + 3)))
    (path : (Workspace.setup (services := services) scratch source).Path) :
    (Workspace.setup scratch source).resourcePool path ≤ preparationPool extra services := by
  unfold Workspace.setup at path ⊢
  unfold preparationPool
  refine seq_le (ClassicalRoutines.TerminalDecode.into (model := Model .empty services)
    .littleEndian source (Workspace.slot scratch (Workspace.maskSlot extra)))
    (Workspace.seed scratch
        (List.finRange (passes extra))) path ?_ ?_
  · exact ClassicalRoutines.TerminalDecode.terminalDecode_intoFromBitRefs_pool_le
      (model := Model .empty services) .littleEndian (fun i => .bitsGet source i)
        (Workspace.slot scratch (Workspace.maskSlot extra)) path.1
  · unfold Circuit.resourcePool
    exact (congrArg ResourcePool.ofList
      (Workspace.seed_events (services := services) scratch
        (List.finRange (passes extra)) path.2)).le

lemma scope_pool_le
    (path : (scopedRestore (services := services) frame physical sameWires placement cells
      distinct measured temporary table).Path) :
    (scopedRestore frame physical sameWires placement cells distinct measured temporary
      table).resourcePool path ≤ scopePool extra services lowWidth highRemaining := by
  refine withCellsWithQuantumWiresFrom_pool_le (model := Model .empty services)
    (Transport.id ctx) rfl (Workspace.shapes extra)
    (innerBody frame physical sameWires placement cells distinct measured temporary table)
    (scopePool extra services lowWidth highRemaining) ?_ path
  intro inner scratch _ lift _ same extension selected
  unfold innerBody prepared at selected ⊢
  unfold scopePool
  refine seq_le _ _ selected
    (preparation_pool_le (services := services) scratch (lift.liftInput measured) selected.1) ?_
  rw [Circuit.resourcePool_embed]
  exact restoration_pool_le (Workspace.regs scratch) lift frame physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (placement.underPrefix extension) cells distinct temporary table selected.2

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
