/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Readouts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Resources
import all QuantumAlg.Core.Execution.Trace.Bounds
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Independent complete allowances of the original one-shot compatibility execution -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

private def terminalEvents (N : Nat) : ResourcePool (model N) :=
  measurementBits N • ResourcePool.singleton (model := model N) (.measurement (2 : ℕ+)) +
    ResourcePool.singleton (model := model N)
      (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))

private def terminalDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  measurementBits N * duration (.measurement (2 : ℕ+)) +
    duration (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))

/-- The selected native ledger and the original measured-and-packed allowance. -/
def chargedMemberEventBudget (N : Nat) : ResourcePool (model N) :=
  StoredOperands.compatibleSelectedEvents N + terminalEvents N

/-- Include the existing parallel zero preparation of the original bank. -/
def chargedSampleEventBudget (N : Nat) : ResourcePool (model N) :=
  preparationEventBudget N + chargedMemberEventBudget N

/-- The true classical timing allowance becomes part of the same one-shot execution. -/
def chargedMemberDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  StoredOperands.compatibleSelectedDuration N duration + terminalDuration N duration

/-- The original zero preparation precedes the actual paid member. -/
def chargedSampleDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  preparationDuration N duration + chargedMemberDuration N duration

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The original body charges every actual selected event, measurement and terminal write. -/
lemma declaredSample_body_resourcePool (parameter : CInputRef base (ParameterShape N))
    (path : (body base noQuantum N parameter).Path) :
    (body base noQuantum N parameter).resourcePool path ≤ chargedMemberEventBudget N := by
  change (selected base noQuantum N parameter).resourcePool path.1 +
    (ResourcePool.ofList ((Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).eventTrace path.2.1) +
      ResourcePool.singleton (model := model N)
        (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))) ≤ _
  rw [readouts_events, ResourcePool.ofList_replicate]
  exact add_le_add (selected_resourcePool base noQuantum N parameter path.1) le_rfl

/-- Paid preparation and original measurement timing follow actual chronological order. -/
lemma declaredSample_body_depth (parameter : CInputRef base (ParameterShape N))
    (duration : Resource.Event (model N) → Nat)
    (path : (body base noQuantum N parameter).Path) :
    (body base noQuantum N parameter).depth duration path ≤ chargedMemberDuration N duration := by
  change (selected base noQuantum N parameter).depth duration path.1 +
    ((Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).depth duration path.2.1 +
      duration (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))) ≤ _
  rw [readouts_depth]
  exact Nat.add_le_add_right
    (StoredOperands.compatibleSelected_accounted base noQuantum N parameter duration path.1).2 _

/-- The original one-shot code has the independent complete event allowance. -/
lemma declaredSample_resourcePool (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) :
    (code base noQuantum N parameter).resourcePool path ≤ chargedSampleEventBudget N := by
  rw [code_resourcePool]
  have prepared := declaredSample_prepare_resourcePool base noQuantum N path.1
  change ResourcePool.ofList ((prepare base noQuantum N).eventTrace path.1) = _ at prepared
  rw [prepared]
  exact add_le_add le_rfl
    (add_le_add (selected_resourcePool base noQuantum N parameter path.2.2.1) le_rfl)

/-- All of the new native timing is included before the old readout and packing. -/
lemma declaredSample_depth (parameter : CInputRef base (ParameterShape N))
    (duration : Resource.Event (model N) → Nat) (path : (code base noQuantum N parameter).Path) :
    (code base noQuantum N parameter).depth duration path ≤ chargedSampleDuration N duration := by
  change (prepare base noQuantum N).depth duration path.1 +
    (((MeasurementCells.allocate (model := model N)
      (Native.bankContext base noQuantum N) 2 (measurementBits N)).depth duration path.2.1.1 + 0) +
      (body base noQuantum N parameter).depth duration path.2.2) ≤ _
  rw [declaredSample_prepare_depth, MeasurementCells.allocate_depth, Nat.zero_add]
  exact Nat.add_le_add_left
    (declaredSample_body_depth base noQuantum N parameter duration path.2.2) _

private abbrev observedContext := Native.context base noQuantum N

private abbrev observationReadouts : Circuit (model N) (observedContext base noQuantum N)
    (observedContext base noQuantum N) :=
  Circuit.measurementSequence (gates := AlgorithmGate.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N)) (operations := BitWord.model)
    (readouts base noQuantum N)

/-- Terminal reads and packing write existing cells after the actual paid scope has exited. -/
lemma declaredSample_body_peakResidentSpace (parameter : CInputRef base (ParameterShape N))
    (path : (body base noQuantum N parameter).Path) :
    (body base noQuantum N parameter).peakResidentSpace path ≤
      StoredOperands.compatibleSelectedScratch N +
        (observedContext base noQuantum N).residentSpace := by
  let measured := observationReadouts base noQuantum N
  let written := Circuit.classical (model := model N) (allowAllocation := true)
    (BitWord.application (packing base noQuantum N))
  let prior := selected base noQuantum N parameter
  have observed :=
    (StoredOperands.compatibleSelected_space_le base noQuantum N parameter path.1).1
  have readoutsBound : measured.peakResidentSpace path.2.1 ≤
      (observedContext base noQuantum N).residentSpace := by
    apply Circuit.peakResidentSpace_le_of_visited
    intro context present
    rw [Circuit.measurementSequence_visitedContexts] at present
    rw [(List.mem_replicate.mp present).2]
  have stored : written.peakResidentSpace path.2.2 =
      (observedContext base noQuantum N).residentSpace :=
    SpacePool.max_zero _
  have plain : (observedContext base noQuantum N).residentSpace ≤
      StoredOperands.compatibleSelectedScratch N +
        (observedContext base noQuantum N).residentSpace :=
    le_add_of_nonneg_left zero_le
  have recorded := (Circuit.peakResidentSpace_seq measured written path.2).le.trans
    (SpacePool.max_le (readoutsBound.trans plain) (stored.trans_le plain))
  exact (Circuit.peakResidentSpace_seq prior (measured.seq written) path).le.trans
    (SpacePool.max_le observed recorded)

/-- Terminal reads and packing write existing cells after the actual paid scope has exited. -/
lemma declaredSample_body_peakAuxiliarySpace (parameter : CInputRef base (ParameterShape N))
    (path : (body base noQuantum N parameter).Path) :
    (body base noQuantum N parameter).peakAuxiliarySpace path ≤
      StoredOperands.compatibleSelectedScratch N +
        (observedContext base noQuantum N).auxiliarySpace := by
  let measured := observationReadouts base noQuantum N
  let written := Circuit.classical (model := model N) (allowAllocation := true)
    (BitWord.application (packing base noQuantum N))
  let prior := selected base noQuantum N parameter
  have observed :=
    (StoredOperands.compatibleSelected_space_le base noQuantum N parameter path.1).2
  have readoutsBound : measured.peakAuxiliarySpace path.2.1 ≤
      (observedContext base noQuantum N).auxiliarySpace := by
    apply Circuit.peakAuxiliarySpace_le_of_visited
    intro context present
    rw [Circuit.measurementSequence_visitedContexts] at present
    rw [(List.mem_replicate.mp present).2]
  have stored : written.peakAuxiliarySpace path.2.2 =
      (observedContext base noQuantum N).auxiliarySpace :=
    SpacePool.max_zero _
  have plain : (observedContext base noQuantum N).auxiliarySpace ≤
      StoredOperands.compatibleSelectedScratch N +
        (observedContext base noQuantum N).auxiliarySpace :=
    le_add_of_nonneg_left zero_le
  have recorded := (Circuit.peakAuxiliarySpace_seq measured written path.2).le.trans
    (SpacePool.max_le (readoutsBound.trans plain) (stored.trans_le plain))
  exact (Circuit.peakAuxiliarySpace_seq prior (measured.seq written) path).le.trans
    (SpacePool.max_le observed recorded)

private lemma sample_visited (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) (frame : RuntimeCtx .quantum)
    (present : frame ∈ (code base noQuantum N parameter).visitedContexts path) :
    frame = base ∨
      (∃ used, used ≤ measurementBits N ∧
        frame = MeasurementCells.context (Native.bankContext base noQuantum N) 2 used) ∨
      frame = Native.context base noQuantum N ∨
        frame ∈ (body base noQuantum N parameter).visitedContexts path.2.2 := by
  change frame ∈ List.append (α := RuntimeCtx .quantum)
    [base, Native.bankContext base noQuantum N]
    (List.append (α := RuntimeCtx .quantum)
      (List.append (α := RuntimeCtx .quantum)
        ((MeasurementCells.allocate (model := model N)
          (Native.bankContext base noQuantum N) 2 (measurementBits N)).visitedContexts path.2.1.1)
        [Native.cellsContext base noQuantum N, Native.context base noQuantum N])
      ((body base noQuantum N parameter).visitedContexts path.2.2)) at present
  simp only [List.append_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with (first | bank) | (allocation | (cells | final)) | sampled
  · exact Or.inl first
  · exact Or.inr (Or.inl ⟨0, Nat.zero_le _, bank⟩)
  · exact Or.inr (Or.inl (MeasurementCells.allocate_visitedContexts _ _ _ _ _ allocation))
  · exact Or.inr (Or.inl ⟨measurementBits N, le_rfl, cells⟩)
  · exact Or.inr (Or.inr (Or.inl final))
  · exact Or.inr (Or.inr (Or.inr sampled))

/-- Initial allocation and all actual selected workspaces fit the complete resident allowance. -/
lemma declaredSample_peakResidentSpace (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) :
    (code base noQuantum N parameter).peakResidentSpace path ≤
      StoredOperands.compatibleSelectedScratch N +
        (Native.context base noQuantum N).residentSpace := by
  have live : (Native.context base noQuantum N).residentSpace ≤
      StoredOperands.compatibleSelectedScratch N +
        (Native.context base noQuantum N).residentSpace :=
    le_add_of_nonneg_left zero_le
  apply Circuit.peakResidentSpace_le_of_visited
  intro frame present
  rcases sample_visited base noQuantum N parameter path frame present with
    first | cells | final | sampled
  · apply le_trans _ live
    subst frame
    rw [declaredSample_context_residentSpace]
    intro axis
    exact Nat.le_add_left _ _
  · apply le_trans _ live
    obtain ⟨used, bounded, rfl⟩ := cells
    refine (MeasurementCells.context_residentSpace_mono _ 2 bounded).trans ?_
    change (Native.cellsContext base noQuantum N).residentSpace ≤
      SpacePool.ofShape (.bits (measurementBits N)) +
        (Native.cellsContext base noQuantum N).residentSpace
    intro axis
    exact Nat.le_add_left _ _
  · exact final ▸ live
  · exact ((body base noQuantum N parameter).residentSpace_le_peak_of_visited
      path.2.2 frame sampled).trans (declaredSample_body_peakResidentSpace
        base noQuantum N parameter path.2.2)

/-- Initial allocation and every actual selected workspace fit the auxiliary allowance. -/
lemma declaredSample_peakAuxiliarySpace (parameter : CInputRef base (ParameterShape N))
    (path : (code base noQuantum N parameter).Path) :
    (code base noQuantum N parameter).peakAuxiliarySpace path ≤
      StoredOperands.compatibleSelectedScratch N +
        (Native.context base noQuantum N).auxiliarySpace := by
  have live : (Native.context base noQuantum N).auxiliarySpace ≤
      StoredOperands.compatibleSelectedScratch N +
        (Native.context base noQuantum N).auxiliarySpace :=
    le_add_of_nonneg_left zero_le
  apply Circuit.peakAuxiliarySpace_le_of_visited
  intro frame present
  rcases sample_visited base noQuantum N parameter path frame present with
    first | cells | final | sampled
  · apply le_trans _ live
    subst frame
    rw [declaredSample_context_auxiliarySpace]
    intro axis
    exact Nat.le_add_left _ _
  · apply le_trans _ live
    obtain ⟨used, bounded, rfl⟩ := cells
    refine (MeasurementCells.context_auxiliarySpace_mono _ 2 bounded).trans ?_
    change (Native.cellsContext base noQuantum N).auxiliarySpace ≤
      SpacePool.ofShape (.bits (measurementBits N)) +
        (Native.cellsContext base noQuantum N).auxiliarySpace
    intro axis
    exact Nat.le_add_left _ _
  · exact final ▸ live
  · exact ((body base noQuantum N parameter).auxiliarySpace_le_peak_of_visited
      path.2.2 frame sampled).trans (declaredSample_body_peakAuxiliarySpace
        base noQuantum N parameter path.2.2)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
