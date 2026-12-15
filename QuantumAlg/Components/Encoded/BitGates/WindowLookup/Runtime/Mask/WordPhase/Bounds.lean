/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Parity.Word.Preparation
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Scoped
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Budget
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.WordPhase.Events
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Unlookup.QuantumIO

/-! # Quantitative contract of a measured restoration including its paid preparation -/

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

def charges (extra lowWidth highRemaining : Nat) : Nat :=
  2 ^ (highRemaining + 1) * 2 ^ lowWidth * (5 + 2 * passes extra)

structure Bounds (extra lowWidth highRemaining : Nat)
    (pool : ResourcePool (Model .empty services)) (time : Nat) : Prop where
  lower : extra + 3 + Workspace.seedCost extra + charges extra lowWidth highRemaining ≤
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight pool
  upper : ResourcePool.weightedCount Resource.Event.classicalOperationWeight pool ≤
    2 * (extra + 3) + Workspace.seedCost extra + charges extra lowWidth highRemaining
  schedule : time ≤
    2 * (2 ^ lowWidth + lowWidth) + ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8)
  nonclassical : ∀ event : Resource.Event (Model .empty services),
    (∀ coordinate, event ≠ .classicalOperation coordinate) → ResourcePool.count event pool ≤
      ResourcePool.count event (RuntimeUnlookup.restorationEnvelope services (extra + 3) lowWidth
        highRemaining)

lemma same_nonclassical (extra lowWidth highRemaining : Nat)
    (event : Resource.Event (Model .empty services))
    (other : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ResourcePool.count event (restorationEnvelope extra services lowWidth highRemaining) =
      ResourcePool.count event (RuntimeUnlookup.restorationEnvelope services (extra + 3) lowWidth
        highRemaining) := by
  simp only [restorationEnvelope, RuntimeUnlookup.restorationEnvelope,
    phaseEnvelope, RuntimeUnlookup.phaseEnvelope, halfEnvelope, RuntimeUnlookup.halfEnvelope,
    envelope, RuntimeRow.rowEnvelope, ResourcePool.count_add, ResourcePool.count_nsmul,
    Registers.events_count_zero extra event other, FixedUnlookup.parity_count_zero event other]

private lemma add_preparation (pool : ResourcePool (Model .empty services)) (time : Nat)
    (classical : ResourcePool.weightedCount Resource.Event.classicalOperationWeight pool =
      charges extra lowWidth highRemaining)
    (depth : time ≤ 2 * (2 ^ lowWidth + lowWidth) +
      ((2 * lowWidth + 8) * 2 ^ (highRemaining + 1) - 8))
    (gates : pool ≤ restorationEnvelope extra services lowWidth highRemaining)
    {inner : RuntimeCtx .quantum} (scratch : Cells inner (Workspace.shapes extra))
    (source : CInputRef inner (.bits (extra + 3)))
    (path : (Workspace.setup (services := services) scratch source).Path) :
    Bounds extra lowWidth highRemaining
      ((Workspace.setup scratch source).resourcePool path + pool)
      ((Workspace.setup scratch source).quantumTime path + time) := by
  have cost := Workspace.setup_classical_cost scratch source path
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ResourcePool.weightedCount_add, classical]
    exact Nat.add_le_add_right cost.1 _
  · rw [ResourcePool.weightedCount_add, classical]
    exact Nat.add_le_add_right cost.2 _
  · rw [Workspace.setup_quantumTime, Nat.zero_add]
    exact depth
  · intro event other
    rw [ResourcePool.count_add, Workspace.setup_nonclassical scratch source path event other,
      Nat.zero_add, ← same_nonclassical extra _ _ event other]
    exact ResourcePool.le_iff_count.mp gates event

lemma scope_bounds
    (path : (scopedRestore (services := services) frame physical sameWires placement cells
      distinct measured temporary table).Path) :
    Bounds extra lowWidth highRemaining
      ((scopedRestore frame physical sameWires placement cells distinct measured temporary
        table).resourcePool path)
      ((scopedRestore frame physical sameWires placement cells distinct measured temporary
        table).quantumTime path) := by
  refine withCellsWithQuantumWiresFrom_property (model := Model .empty services)
    (Transport.id ctx) rfl (Workspace.shapes extra)
    (innerBody frame physical sameWires placement cells distinct measured temporary table)
    (fun _ _ code => ∀ selected : code.Path, Bounds extra lowWidth highRemaining
      (code.resourcePool selected) (code.quantumTime selected))
    (fun _ _ _ _ _ _ available => available) ?_ path
  intro inner scratch _ lift _ same extension selected
  unfold innerBody prepared at selected ⊢
  obtain ⟨init, tail⟩ := selected
  rw [Circuit.quantumTime_seq, Circuit.quantumTime_embed]
  let wires := sameWires.trans (quantumLayout_wires_of_quantumWires same)
  let placed := placement.underPrefix extension
  let regs := Workspace.regs scratch
  change Bounds extra _ _ (ResourcePool.ofList (_ ++ _)) _
  rw [ResourcePool.ofList_append]
  exact add_preparation _ _
    (restoration_classical regs lift frame physical wires placed cells distinct temporary
      table tail)
    (restoration_quantumTime_le regs lift frame physical wires placed cells distinct temporary
      table tail)
    (restoration_pool_le regs lift frame physical wires placed cells distinct temporary table tail)
    scratch (lift.liftInput measured) init

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.WordPhase
