/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Geometry
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Ready
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Canonical
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Entrance
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Sampling.Original.Retained

/-! # The exact canonical frame supplies the real admitted input, seed and retained slots -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace AllocationSource RetryController

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (source : KnownOrderProblem G)

local notation "geom" => Geometry.ofProblem source
local notation "m" => Geometry.model geom G
/-- The source problem's oracle environment at its canonical binary geometry. -/
public abbrev proofEnvironment : (Geometry.model (Geometry.ofProblem source) G).Environment :=
  sourceEnvironment (Geometry.ofProblem source) source (Eq.refl (Geometry.ofProblem source))

private abbrev proofFrame := (actualScopeFrame (Geometry.ofProblem source) G).2

private abbrev seedContext := (actualScopeFrame geom G).1

private def canonicalReadoutCells : Fin (capacity geom) →
    Fin ((geom).phaseWidth + (geom).phaseWidth) → CWriteRef (seedContext source) (.finite 2) :=
  liftedSampleCell geom G (capacity geom) (scopedReadoutCarry geom G (proofFrame source).transport)

private lemma canonicalScope_samples (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth) :
    ∀ slot, List.ofFn ((actualScope geom G fits).readouts slot) =
      List.ofFn (nativeReadout geom (actualScope geom G fits).same
        (canonicalReadoutCells source slot)) ∧
      (actualScope geom G fits).samples slot =
        actualSample source (canonicalReadoutCells source) slot := by
  let terminal := proofFrame source
  exact scopedRoundsAt_readouts geom G fits terminal.cells terminal.distinct terminal.transport
    terminal.same terminal.extension

private lemma countStorage_awayFrom_write {before after : RuntimeCtx .quantum}
    {countShape shape : CShape} (carry : Transport before after)
    (count : CWriteRef after countShape) (write : CWriteRef before shape)
    (apart : count.key ∉ (carry.liftInput (.storage write.toCStorageRef)).storageKeys) :
    (carry.liftWrite write).key ∉
      (CInputRef.storage count.toCStorageRef).storageKeys := by
  rw [Transport.liftWrite_input] at apart
  intro present
  exact apart (List.mem_singleton.mpr (List.mem_singleton.mp present).symm)

private lemma scopedRoundsAt_slotRefs (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (controlShapes geom ++ retryShapes geom))
    (distinct : cells.Distinct) (lift : Transport (resultContext geom G) inner)
    (separated : cells.TransportSeparated lift)
    (same : (resultContext geom G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geom G) inner) :
    let current := loadedScope geom G fits cells distinct lift same extension
    let carry := scopedReadoutCarry geom G lift
    RetainedSlotRefs source current.inputs.order current.reset current.reads
      (liftedSampleCell geom G (capacity geom) carry) := by
  let current := loadedScope geom G fits cells distinct lift same extension
  let retain := RetainedCells.transport (measured geom G) (resultShapes geom)
  let carry := scopedReadoutCarry geom G lift
  have slots : ∀ {shape : CShape} (read : CInputRef (measured geom G) shape),
      current.reads.slot.key ∉ (carry.liftInput read).storageKeys ∧
        current.reads.active.key ∉ (carry.liftInput read).storageKeys := by
    intro shape read
    have separate := (scopedRead_controls geom G fits cells distinct lift same extension separated
      (retain.liftInput read)).1
    have composed := Transport.liftInput_compose retain lift read
    exact composed.symm ▸ separate
  have outsideCount {shape : CShape} (write : CWriteRef (measured geom G) shape) :
      (carry.liftWrite write).key ∉ current.reads.count.storageKeys := by
    have apart := scopedCount_awayFrom_transported geom G fits cells distinct lift same extension
      separated (.storage write.toCStorageRef)
    have separate := countStorage_awayFrom_write carry current.retry.count write apart
    have countRef := scopedRoundsAt_count_ref geom G fits cells distinct lift same extension
    exact countRef.symm ▸ separate
  have orderApart := scopedReadouts_awayFrom_order geom G fits cells distinct lift same extension
  have nonempty : 0 < capacity geom := by
    unfold capacity retryCapacity
    positivity
  have phasePositive : 0 < (geom).phaseWidth + (geom).phaseWidth := by omega
  have resetOrder : current.reset.key ∉ current.inputs.order.storageKeys :=
    (orderApart ⟨0, nonempty⟩ ⟨0, phasePositive⟩).1
  refine ⟨liftedSampleCell_keys_injective geom G (capacity geom) carry, ?_, ?_,
    outsideCount (resetCell geom G (capacity geom)), fun slot bit => (orderApart slot bit).2,
    fun slot bit => outsideCount (sampleCell geom G (capacity geom) slot bit)⟩
  · intro slot
    have controls := slots (sampleRead geom G (capacity geom) slot)
    exact ⟨controls.1, controls.2, liftedSample_reset_disjoint geom (capacity geom) carry slot⟩
  · have controls := slots (readoutInputs geom G (capacity geom)).order
    exact ⟨controls.1, controls.2, resetOrder⟩

/-- The actual scoped count, controls and physical destinations support the same retained law. -/
lemma canonicalScope_slotRefs (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth) :
    let current := actualScope geom G fits
    RetainedSlotRefs source current.inputs.order current.reset current.reads
      (canonicalReadoutCells source) := by
  let terminal := proofFrame source
  exact scopedRoundsAt_slotRefs source fits terminal.cells terminal.distinct terminal.transport
    terminal.separated terminal.same terminal.extension

/-- The borrowed original three values are supported after actual preparation and all pushes. -/
lemma canonicalScope_input_matches (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (inputContext geom G) Reference ((m).HiddenState × H))
    (admitted : PositiveStores state (fun store => (inputRefs geom G).Matches store source)) :
    PositiveStores (actualScopeInput geom G (proofEnvironment source) Reference state)
      (fun store => (actualScope geom G fits).inputs.Matches store source) := by
  let bank := (prepareBank geom G).execute (proofEnvironment source) Reference state
  let readout := (allocateReadouts geom G (capacity geom)).execute (proofEnvironment source)
    Reference bank
  let result := (allocateResult geom G).execute (proofEnvironment source) Reference readout
  have prepared := prepareBank_matches geom G source (proofEnvironment source) state admitted
  have measured := allocateReadouts_matches geom G source (proofEnvironment source) (capacity geom)
    bank prepared
  have allocated := allocateResult_matches geom G source (proofEnvironment source) readout measured
  have pushed := terminalState_matches geom G (resultInputs geom G) source
    (controlShapes geom ++ retryShapes geom) result allocated
  have sameInputs := scopedRoundsAt_borrowed_inputs geom G fits (proofFrame source).cells
    (proofFrame source).distinct
    (proofFrame source).transport (proofFrame source).same (proofFrame source).extension
  change PositiveStores (actualScopeInput geom G (proofEnvironment source) Reference state)
    (fun store => (actualScope geom G fits).inputs.Matches store source)
  change (actualScope geom G fits).inputs = _ at sameInputs
  rw [sameInputs]
  exact pushed

/-- The canonical terminal state begins from the actual zero bank and normalized oracle input. -/
lemma canonicalScope_input_seeded
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (inputContext geom G) Reference ((m).HiddenState × H))
    (normalized : state.IsNormalized) :
    let entered := actualScopeInput geom G (proofEnvironment source) Reference state
    entered.IsNormalized ∧ BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel
      entered := by
  let bank := (prepareBank geom G).execute (proofEnvironment source) Reference state
  let readout := (allocateReadouts geom G (capacity geom)).execute (proofEnvironment source)
    Reference bank
  let result := (allocateResult geom G).execute (proofEnvironment source) Reference readout
  have prepared := prepareBank_seeded geom G (proofEnvironment source) state
  have readouts := allocateReadouts_seeded geom G (capacity geom) (proofEnvironment source) bank
    prepared
  have bankNorm : bank.IsNormalized :=
    ((prepareBank geom G).execute_mass (proofEnvironment source) Reference state).trans normalized
  have normal : readout.IsNormalized :=
    ((allocateReadouts geom G (capacity geom)).execute_mass (proofEnvironment source) Reference
      bank).trans
      bankNorm
  have resultNorm : result.IsNormalized :=
    ((allocateResult geom G).execute_mass (proofEnvironment source) Reference readout).trans normal
  have allocated := allocateResult_seeded geom G (proofEnvironment source) Reference readout
    readouts
  exact terminalState_seeded (controlShapes geom ++ retryShapes geom) result resultNorm allocated

private lemma scopedRoundsAt_calibrated_ready (nontrivial : source.order ≠ 1)
    (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (controlShapes geom ++ retryShapes geom))
    (distinct : cells.Distinct) (lift : Transport (resultContext geom G) inner)
    (same : (resultContext geom G).quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix (resultContext geom G) inner)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State inner Reference ((m).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (loadedScope geom G fits cells distinct lift same extension).inputs.Matches store source))
    (seeded : BasisSeeded.Holds inner.quantumLayout.zeroLabel state) :
    let stage := loadedScope geom G fits cells distinct lift same extension
    let calibrate := Binary.RetryController.into (model := m) stage.inputs.order stage.retry
    SamplingReady source stage.inputs.order stage.reads
      (cappedRetryCount source.order (geom).orderWidth (geom).phaseWidth)
      (calibrate.execute (proofEnvironment source) Reference state) := by
  let stage := loadedScope geom G fits cells distinct lift same extension
  have empty := canonicalScope_no_borrowed geom G extension
  obtain ⟨⟨orderRef, usesOrder, borrowedOrder⟩, _, _⟩ :=
    scopedInputs_borrowed geom G fits cells distinct lift same extension
  have countRef := scopedRoundsAt_count_ref geom G fits cells distinct lift same extension
  have refsDistinct := scopedRoundsAt_retry_distinct geom G fits cells distinct lift same extension
  exact retryInto_ready source nontrivial stage.inputs empty orderRef usesOrder borrowedOrder
    stage.retry refsDistinct stage.reads countRef (proofEnvironment source) Reference state normal
    seeded admitted

/-- The actual original input and prepared seed determine the exact paid count. -/
lemma canonicalScope_calibrated_ready (nontrivial : source.order ≠ 1)
    (fits : (geom).orderWidth + 1 ≤ (geom).phaseWidth)
    {Reference : Register} {H : Type} [Fintype H]
    (state : State (seedContext source) Reference ((m).HiddenState × H))
    (normal : state.IsNormalized)
    (admitted : PositiveStores state (fun store =>
      (actualScope geom G fits).inputs.Matches store source))
    (seeded : BasisSeeded.Holds (seedContext source).quantumLayout.zeroLabel state) :
    let stage := actualScope geom G fits
    let calibrate := Binary.RetryController.into (model := m) stage.inputs.order stage.retry
    SamplingReady source stage.inputs.order stage.reads
      (cappedRetryCount source.order (geom).orderWidth (geom).phaseWidth)
      (calibrate.execute (proofEnvironment source) Reference state) := by
  let frame := proofFrame source
  exact scopedRoundsAt_calibrated_ready source nontrivial fits frame.cells frame.distinct
    frame.transport frame.same frame.extension state normal admitted seeded

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
