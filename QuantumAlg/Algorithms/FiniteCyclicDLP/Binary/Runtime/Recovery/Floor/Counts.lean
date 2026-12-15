/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Preparation.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Native.Exposure.Resources
import all QuantumAlg.Components.Classical.FiniteCyclicDLP.NormalizedRecovery.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Resources
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Induction
import all QuantumAlg.Core.Base.Accounting.OracleWeight

/-! # The actual paid floor pipeline emits only its native classical operations -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular
open ClassicalRoutines ClassicalRoutines.FiniteCyclicDLP.RawRecovery.Native

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {sourceWidth width : Nat}
    (event : Resource.Event model) (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)

include outside in
private lemma paid_floor_decode_count
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (output : CWriteRef ctx (.unsignedWord (width + width)))
    (path : (measuredDecodeInto (model := model) sample output).Path) :
    ResourcePool.count event ((measuredDecodeInto (model := model) sample output).resourcePool
      path) = 0 := by
  have bound := ResourcePool.le_iff_count.mp
    (measuredDecodeInto_resourcePool_le sample output path) event
  apply Nat.eq_zero_of_le_zero
  refine bound.trans_eq ?_
  simp only [measuredDecodeEnvelope, TerminalDecode.envelope, TerminalDecode.bitEnvelope,
    ResourcePool.count_scale,
    ResourcePool.count_add,
    ResourcePool.count_singleton, measuredPackEvent, TerminalDecode.shiftEvent,
    TerminalDecode.incrementEvent, outside, ite_false, Nat.add_zero, Nat.mul_zero]

include outside in
private lemma paid_floor_preparation_count
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (refs : PreparationRefs ctx width)
    (path : (floorPreparation (model := model) order sample refs).Path) :
    ResourcePool.count event ((floorPreparation (model := model) order sample refs).resourcePool
      path) = 0 := by
  have decode := paid_floor_decode_count event outside sample refs.decoded path.1.1.1
  have split := Word.Split.splitInto_events (model := model) refs.split path.1.1.2
  have seed := preparationSeed_eventTrace (model := model) refs.denominator path.1.2.2
  have scale := scalePairBody_eventTrace (model := model) (scaleRead refs.rawLeft)
    (scaleRead refs.rawRight) (scaleRead refs.modulusWide) (scaleRead refs.denominator)
    refs.product refs.division refs.left refs.right path.2.1
  have final := preparationFinalize_eventTrace (model := model) refs path.2.2
  let loaded := BitWord.instruction (execution := model)
    (ClassicalOp.wordResize sourceWidth (width + 1) ctx order refs.modulusWide)
  have loadCount : ResourcePool.count event (loaded.resourcePool path.1.2.1) = 0 := by
    unfold loaded Circuit.resourcePool
    rw [BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_cons,
      ResourcePool.ofList_nil, add_zero, ResourcePool.count_singleton]
    exact ite_eq_right (outside _)
  let decoder := measuredDecodeInto (model := model) sample refs.decoded
  let splitter := Word.Split.splitInto (model := model) refs.split
  let seeded := scaleSeed (model := model) refs.denominator
  let scales := preparationScale (model := model) refs
  let finalize := preparationFinalize (model := model) refs
  let first := decoder.seq splitter
  let orderSeed := loaded.seq seeded
  let last := scales.seq finalize
  change ResourcePool.count event (((first.seq orderSeed).seq last).resourcePool path) = 0
  have outer := Circuit.resourcePool_count_seq (first.seq orderSeed) last event path
  have left := Circuit.resourcePool_count_seq first orderSeed event path.1
  have decodeCost := Circuit.resourcePool_count_seq decoder splitter event path.1.1
  have seedCost := Circuit.resourcePool_count_seq loaded seeded event path.1.2
  have finishCost := Circuit.resourcePool_count_seq scales finalize event path.2
  refine outer.trans (congrArg₂ Nat.add (left.trans
    (congrArg₂ Nat.add decodeCost seedCost)) finishCost) |>.trans ?_
  change ResourcePool.count event ((measuredDecodeInto (model := model)
    sample refs.decoded).resourcePool path.1.1.1) + _ + (_ + _) + (_ + _) = 0
  rw [decode]
  change 0 + ResourcePool.count event (ResourcePool.ofList
    ((Word.Split.splitInto (model := model) refs.split).eventTrace path.1.1.2)) +
    (ResourcePool.count event (loaded.resourcePool path.1.2.1) +
      ResourcePool.count event (ResourcePool.ofList
        ((scaleSeed (model := model) refs.denominator).eventTrace path.1.2.2))) +
    (ResourcePool.count event (ResourcePool.ofList
      ((preparationScale (model := model) refs).eventTrace path.2.1)) +
      ResourcePool.count event (ResourcePool.ofList
        ((preparationFinalize (model := model) refs).eventTrace path.2.2))) = 0
  change (preparationScale (model := model) refs).eventTrace path.2.1 = _ at scale
  rw [split, loadCount, seed, scale, final]
  cases negateBranchZero path.2.2.2.2 <;>
    simp [preparationSeedEvents, Word.Split.splitTrace, Word.Split.shiftTrace,
      Word.PowerOfTwo.shiftTrace, scaleBodyEvents, negateEvents, ResourcePool.ofList_append,
      ResourcePool.ofList_cons, ResourcePool.count_add, ResourcePool.count_singleton,
      ResourcePool.count_ofList, List.count_replicate, outside]

include outside in
private lemma paid_inverse_count
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (status : CWriteRef ctx .bit) (inverse : CWriteRef ctx (.unsignedWord width))
    (path : (NumberTheory.Checked.Native.Shared.withCheckedInverse (model := model)
      coefficient modulus status inverse).Path) :
    ResourcePool.count event ((NumberTheory.Checked.Native.Shared.withCheckedInverse
      (model := model) coefficient modulus status inverse).resourcePool path) = 0 := by
  classical
  let weight := fun charge : Resource.Event model => if charge = event then 1 else 0
  have zero := NumberTheory.Checked.Native.Shared.withCheckedInverse_trace_weight_zero modulus
    coefficient status inverse weight (fun coord => ite_eq_right (outside coord)) path
  rw [← ResourcePool.weightedCount_eq_count_of_indicator weight event (fun _ => rfl)]
  unfold Circuit.resourcePool
  rw [ResourcePool.weightedCount_ofList]
  exact zero

include outside in
private lemma normalized_exposure_count
    (input : CInputRef ctx (FiniteCyclicDLP.InputShape width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (success : CInputRef ctx .bit)
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (withSelectedExposure (model := model) input modulus success status candidate
      reconstruction).Path) :
    ResourcePool.count event ((withSelectedExposure (model := model) input modulus success status
      candidate reconstruction).resourcePool path) = 0 := by
  unfold Circuit.resourcePool
  rw [withSelectedExposure_eventTrace]
  cases exposureBranchSelected path.1 <;>
    simp [selectedExposureEvents,
      ClassicalRoutines.FiniteCyclicDLP.NormalizedRecovery.Native.recoveryEvents,
      exposureCopyEvents, ResourcePool.ofList_cons, ResourcePool.count_add,
      ResourcePool.count_singleton, outside]

omit [BitWord.Selected model] in
private lemma scoped_zero_count (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (move : Transport ctx inner) → cells.TransportSeparated move →
        Circuit model inner inner)
    (zero : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (move : Transport ctx inner)
      (separated : cells.TransportSeparated move)
      (path : (body cells distinct move separated).Path),
      ResourcePool.count event
        ((body cells distinct move separated).resourcePool path) = 0)
    (path : (withCells ctx shapes body).Path) :
    ResourcePool.count event ((withCells ctx shapes body).resourcePool path) = 0 :=
  withCellsFrom_property (Transport.id ctx) shapes body
    (fun _ code => ∀ path, ResourcePool.count event (code.resourcePool path) = 0)
    (fun _ _ _ _ _ available => available) zero path

include outside in
private lemma floorCheckedExposure_count (refs : PreparationRefs ctx width)
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorCheckedExposure (model := model) refs status candidate reconstruction).Path) :
    ResourcePool.count event
      ((floorCheckedExposure (model := model) refs status candidate reconstruction).resourcePool
        path) = 0 := by
  unfold floorCheckedExposure
  refine scoped_zero_count event _ _ ?_ path
  intro inner cells distinct lift separated selected
  let left := lift.liftInput (scaleRead refs.left)
  let right := lift.liftInput (scaleRead refs.negatedRight)
  let modulus := lift.liftInput (scaleRead refs.modulusWide)
  let success := checkedSuccessCell cells
  let inverse := checkedInverseCell cells
  let checked := NumberTheory.Checked.Native.Shared.withCheckedInverse (model := model)
    left modulus success inverse
  let input := CInputRef.product left (.product right (scaleRead inverse))
  let expose := withSelectedExposure (model := model) input modulus (scaleRead success)
    (lift.liftWrite status) (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  change ResourcePool.count event ((checked.seq expose).resourcePool selected) = 0
  refine (Circuit.resourcePool_count_seq checked expose event selected).trans ?_
  exact (congrArg₂ Nat.add (paid_inverse_count event outside left modulus success inverse
    selected.1) (normalized_exposure_count event outside input modulus (scaleRead success)
    (lift.liftWrite status) (lift.liftWrite candidate) (lift.liftWrite reconstruction)
    selected.2)).trans (Nat.zero_add _)

include outside in
/-- No quantum oracle or group-service coordinate is produced by the actual floor pipeline. -/
lemma floorIntoCells_nonclassical_count
    (order : CInputRef ctx (.unsignedWord sourceWidth))
    (sample : CInputRef ctx (.fixedVector (width + width) (.finite 2)))
    (status : CWriteRef ctx .bit) (candidate : CWriteRef ctx (.unsignedWord width))
    (reconstruction : CWriteRef ctx .bit)
    (path : (floorIntoCells (model := model) order sample status candidate reconstruction).Path) :
    ResourcePool.count event ((floorIntoCells (model := model) order sample status candidate
      reconstruction).resourcePool path) = 0 := by
  unfold floorIntoCells
  refine scoped_zero_count event _ _ ?_ path
  intro inner cells distinct lift separated selected
  let refs := preparationRefs cells
  let prepare := floorPreparation (model := model) (lift.liftInput order) (lift.liftInput sample)
    refs
  let finish := floorCheckedExposure (model := model) refs (lift.liftWrite status)
    (lift.liftWrite candidate) (lift.liftWrite reconstruction)
  change ResourcePool.count event ((prepare.seq finish).resourcePool selected) = 0
  refine (Circuit.resourcePool_count_seq prepare finish event selected).trans ?_
  exact (congrArg₂ Nat.add (paid_floor_preparation_count event outside (lift.liftInput order)
    (lift.liftInput sample) refs selected.1) (floorCheckedExposure_count event outside refs
    (lift.liftWrite status) (lift.liftWrite candidate) (lift.liftWrite reconstruction)
    selected.2)).trans (Nat.zero_add _)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
