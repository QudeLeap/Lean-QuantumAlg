/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Parameters
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Program.ProductDispatch.Member
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.Selected.Product.FieldCases
import all QuantumAlg.Core.Execution.Selected.Product.Tag
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Composition
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.BankReset
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Round.Budget
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.SuffixResources

/-! # Original native event and live storage bounds for the actual literal measured member -/

namespace QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling (model resultBits)
open ShortDLP.CompiledMAU.Recycling.Measured

noncomputable section

private lemma path_accounting_of_eq {stage : RuntimeCtx .quantum}
    {first second : Circuit model stage stage} (same : first = second) (path : first.Path) :
    let moved := cast (congrArg (fun body : Circuit model stage stage => body.Path) same) path
    first.resourcePool path = second.resourcePool moved ∧
      first.peakResidentSpace path = second.peakResidentSpace moved ∧
      first.peakAuxiliarySpace path = second.peakAuxiliarySpace moved := by
  cases same
  exact ⟨rfl, rfl, rfl⟩

variable [Configuration] (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N count : Nat) (input : Input N) (batch : Fin count) (index : Fin membersPerBatch)

private abbrev caller := frame base N count

private abbrev callerEmpty := frameNoQuantum base noQuantum N count

private abbrev selectedMember := selected base noQuantum N count input batch

private abbrev packedDestination :=
  (transport base noQuantum N count).liftWrite
    (Recycling.ClassicalFrame.packedRef base N count batch index)

private abbrev nativeMember (generator target : (ZMod (modulusWord N).toNat)ˣ) :=
  ShortDLP.CompiledMAU.Recycling.Measured.member (caller base N count)
    (callerEmpty base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (measuredRSA_arithmeticBits_atLeastTwo input) (modulusWord N) generator target

/-- The stored field selects one measured child path and retains the entire live frame. -/
private lemma chosen_accounting
    (path : (selectedMember base noQuantum N count input batch).Path) :
    (∃ generator target childPath,
      (selectedMember base noQuantum N count input batch).resourcePool path =
        (nativeMember base noQuantum N count input generator target).resourcePool childPath) ∧
      (selectedMember base noQuantum N count input batch).peakResidentSpace path =
        (bank base noQuantum N count).residentSpace ∧
      (selectedMember base noQuantum N count input batch).peakAuxiliarySpace path =
        (bank base noQuantum N count).auxiliarySpace := by
  let stage := bank base noQuantum N count
  let operand : CInputRef stage (Circuit.ProductTag.Parameter (modulusBits N)) :=
    storedParameter base noQuantum N count batch
  let alternatives : Fin (2 ^ modulusBits N) → Circuit model stage stage :=
    arm base noQuantum N count input
  let dispatch := Circuit.ProductFieldCases.code (width := modulusBits N) operand alternatives
  let dispatchPath : dispatch.Path := path
  let encoded := Circuit.ProductFieldCases.paths operand alternatives dispatchPath
  let index := Circuit.ProductTag.wordIndex encoded.1.first
  let raw := ProductDispatch.withFirst N index
  let generator := parameterGenerator N raw
  let target := parameterTargetWord N raw
  have unchanged := Circuit.ProductFieldCases.path_accounting operand alternatives
    (fun _ => 0) dispatchPath
  let child := nativeMember base noQuantum N count input generator target
  let placement : ContextEmbedding stage stage := ContextEmbedding.identity stage
  let embedded : Circuit model stage stage := .embed placement child
  have same : alternatives index = embedded := rfl
  let moved : embedded.Path :=
    cast (congrArg (fun body : Circuit model stage stage => body.Path) same) encoded.2
  let pathChild : child.Path := moved
  have along := path_accounting_of_eq same encoded.2
  have embeddedPool : embedded.resourcePool moved = child.resourcePool pathChild :=
    Circuit.resourcePool_embed (allowAllocation := true) placement child pathChild
  have embeddedResident : embedded.peakResidentSpace moved = stage.residentSpace :=
    Circuit.peakResidentSpace_embed (allowAllocation := true) placement child pathChild
  have embeddedAuxiliary : embedded.peakAuxiliarySpace moved = stage.auxiliarySpace :=
    Circuit.peakAuxiliarySpace_embed (allowAllocation := true) placement child pathChild
  exact ⟨⟨generator, target, pathChild, unchanged.2.1.trans (along.1.trans embeddedPool)⟩,
    unchanged.2.2.2.1.trans (along.2.1.trans embeddedResident),
    unchanged.2.2.2.2.trans (along.2.2.trans embeddedAuxiliary)⟩

/-- Charge a selected arithmetic member against any uniform budget, then pay for its suffix. -/
lemma events_of_member_bound (budget : ResourcePool model)
    (bounded : ∀ generator target childPath,
      (nativeMember base noQuantum N count input generator target).resourcePool childPath ≤ budget)
    (path : (code base noQuantum N count input batch index).Path) :
    (code base noQuantum N count input batch index).resourcePool path ≤
      budget + Round.packingBudget (shortLogBits N) (tradeoffBits N) +
        (BankReset.eventBudget (arithmeticBits N) +
          EncodedBit.Word.BasisLoad.xCount (seedLabel (arithmeticBits N) (modulusWord N).toNat) •
            ResourcePool.singleton (model := model) (.gate .singleQubit)) := by
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  obtain ⟨generator, target, childPath, same⟩ :=
    (chosen_accounting base noQuantum N count input batch path.1.1).1
  have first := same.trans_le (bounded generator target childPath)
  have packing := Round.measuredRound_packing_events (caller base N count)
    (callerEmpty base noQuantum N count) m ell width
    (packedDestination base noQuantum N count batch index) path.1.2
  have restart := Round.measuredRound_restart_events (caller base N count)
    (callerEmpty base noQuantum N count) m ell width (modulusWord N) path.2
  have paidPacking : (pack base noQuantum N count batch index).resourcePool path.1.2 ≤
      Round.packingBudget m ell := packing.le
  have paidRestart : (reset base noQuantum N count).resourcePool path.2 ≤
      BankReset.eventBudget width +
        EncodedBit.Word.BasisLoad.xCount (seedLabel width (modulusWord N).toNat) •
          ResourcePool.singleton (model := model) (.gate .singleQubit) := restart
  simpa only [code, selectedMember, Circuit.resourcePool, Circuit.eventTrace,
    ResourcePool.ofList_append] using add_le_add (add_le_add first paidPacking) paidRestart

/-- All actual native events fit the unchanged member, pack, reset and reload budget. -/
lemma events (large : 5 ≤ arithmeticBits N) (positive : 0 < (modulusWord N).toNat)
    (odd : (modulusWord N).getLsbD 0 = true)
    (path : (code base noQuantum N count input batch index).Path) :
    (code base noQuantum N count input batch index).resourcePool path ≤
      Round.eventBudget (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
        (modulusWord N).toNat :=
  events_of_member_bound base noQuantum N count input batch index
    (Resources.memberBudget (shortLogBits N) (tradeoffBits N) (arithmeticBits N))
    (Resources.measuredMember_events (caller base N count) (callerEmpty base noQuantum N count)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (measuredRSA_arithmeticBits_atLeastTwo input) large (modulusWord N) positive odd) path

/-- The member still peaks at the live frame plus every simultaneous reset scratch cell. -/
lemma space (path : (code base noQuantum N count input batch index).Path) :
    let ctx := bank base noQuantum N count
    let scratch := (2 * arithmeticBits N + 4) • SpacePool.ofShape (.finite 2)
    (code base noQuantum N count input batch index).peakResidentSpace path =
        scratch + ctx.residentSpace ∧
      (code base noQuantum N count input batch index).peakAuxiliarySpace path =
        scratch + ctx.auxiliarySpace := by
  intro ctx scratch
  let parent := caller base N count
  let empty := callerEmpty base noQuantum N count
  let m := shortLogBits N
  let ell := tradeoffBits N
  let width := arithmeticBits N
  let chosen := selectedMember base noQuantum N count input batch
  let packed := pack base noQuantum N count batch index
  let restart := reset base noQuantum N count
  let destination := packedDestination base noQuantum N count batch index
  have chosenBounds := (chosen_accounting base noQuantum N count input batch path.1.1).2
  have packResident : packed.peakResidentSpace path.1.2 = ctx.residentSpace :=
    Circuit.peakResidentSpace_classical
      (BitWord.selectedApplication (execution := model)
        (Packing.operation parent empty m ell width destination)) path.1.2
  have packAuxiliary : packed.peakAuxiliarySpace path.1.2 = ctx.auxiliarySpace :=
    Circuit.peakAuxiliarySpace_classical
      (BitWord.selectedApplication (execution := model)
        (Packing.operation parent empty m ell width destination)) path.1.2
  have firstResident :=
    (Circuit.peakResidentSpace_seq chosen packed (path.1.1, path.1.2)).trans
      ((congrArg₂ SpacePool.max chosenBounds.1 packResident).trans (SpacePool.max_self _))
  have firstAuxiliary :=
    (Circuit.peakAuxiliarySpace_seq chosen packed (path.1.1, path.1.2)).trans
      ((congrArg₂ SpacePool.max chosenBounds.2 packAuxiliary).trans (SpacePool.max_self _))
  have restartResident : restart.peakResidentSpace path.2 = scratch + ctx.residentSpace :=
    (Circuit.peakResidentSpace_seq (BankReset.code parent empty m ell width)
      (Reload.code parent empty m ell width (modulusWord N).toNat) (path.2.1, path.2.2)).trans
      ((congrArg₂ SpacePool.max
        (BankReset.measuredBankReset_resident parent empty m ell width path.2.1)
        (Reload.measuredReload_resident parent empty m ell width (modulusWord N).toNat
          path.2.2)).trans (SpacePool.max_eq_left (le_add_of_nonneg_left zero_le)))
  have restartAuxiliary : restart.peakAuxiliarySpace path.2 = scratch + ctx.auxiliarySpace :=
    (Circuit.peakAuxiliarySpace_seq (BankReset.code parent empty m ell width)
      (Reload.code parent empty m ell width (modulusWord N).toNat) (path.2.1, path.2.2)).trans
      ((congrArg₂ SpacePool.max
        (BankReset.measuredBankReset_auxiliary parent empty m ell width path.2.1)
        (Reload.measuredReload_auxiliary parent empty m ell width (modulusWord N).toNat
          path.2.2)).trans (SpacePool.max_eq_left (le_add_of_nonneg_left zero_le)))
  exact ⟨(Circuit.peakResidentSpace_seq (chosen.seq packed) restart (path.1, path.2)).trans
      ((congrArg₂ SpacePool.max firstResident restartResident).trans
        (SpacePool.max_eq_right (le_add_of_nonneg_left zero_le))),
    (Circuit.peakAuxiliarySpace_seq (chosen.seq packed) restart (path.1, path.2)).trans
      ((congrArg₂ SpacePool.max firstAuxiliary restartAuxiliary).trans
        (SpacePool.max_eq_right (le_add_of_nonneg_left zero_le)))⟩

end

end QuantumAlg.Factoring.RSA.Measured.ProductDispatch.Member
