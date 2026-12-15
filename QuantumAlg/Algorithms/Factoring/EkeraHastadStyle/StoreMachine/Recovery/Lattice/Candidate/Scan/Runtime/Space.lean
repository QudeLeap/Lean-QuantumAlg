/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Scan.Runtime.Resources
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Resources

/-! # Peak space of the scan with a read-only modulus -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical

open Execution
open ClassicalRoutines.Modular.NativePower

noncomputable section

private def PowerSpaceFits {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (width : Nat) (code : Circuit model ctx ctx) (path : code.Path) : Prop :=
  code.peakResidentSpace path ≤ ctx.residentSpace + Runtime.Borrowed.scratch model.kind width ∧
    code.peakAuxiliarySpace path ≤ ctx.auxiliarySpace + Runtime.Borrowed.scratch model.kind width

private lemma powerSpaceFits_of_noAllocation {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (width : Nat) (code : Circuit model ctx ctx) (path : code.Path)
    (resident : code.peakResidentSpace path ≤ ctx.residentSpace)
    (auxiliary : code.peakAuxiliarySpace path ≤ ctx.auxiliarySpace) :
    PowerSpaceFits width code path :=
  ⟨resident.trans (le_add_of_nonneg_right zero_le),
    auxiliary.trans (le_add_of_nonneg_right zero_le)⟩

private lemma PowerSpaceFits.seq {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    {width : Nat} (first next : Circuit model ctx ctx) (path : (first.seq next).Path)
    (left : PowerSpaceFits width first path.1) (right : PowerSpaceFits width next path.2) :
    PowerSpaceFits width (first.seq next) path :=
  ⟨(Circuit.peakResidentSpace_seq first next path).le.trans (SpacePool.max_le left.1 right.1),
    (Circuit.peakAuxiliarySpace_seq first next path).le.trans (SpacePool.max_le left.2 right.2)⟩

namespace LatticeCandidatePowerMachine

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

/-- The runtime power reads its actual modulus without adding a second live power package. -/
private lemma runtimeInto_space_le (refs : Refs ctx width exponentWidth)
    (path : (runtimeInto (model := model) refs).Path) :
    PowerSpaceFits width (runtimeInto (model := model) refs) path := by
  let power := Runtime.Borrowed.into (model := model) refs.modulus refs.generator
    refs.exponent refs.power
  let tested := BitWord.instruction (execution := model) (equalityOp refs)
  exact PowerSpaceFits.seq power tested path
    (Runtime.Borrowed.into_space_le refs.modulus refs.generator refs.exponent refs.power path.1)
    (powerSpaceFits_of_noAllocation width tested path.2
      (equality_resident_le refs path.2) (equality_auxiliary_le refs path.2))

end LatticeCandidatePowerMachine

namespace LatticeCandidateSlotMachine

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

/-- The complete actual offset slot reuses its original fixed live context. -/
private lemma runtimeInto_space_le (refs : Refs ctx coordinateWidth modulusWidth)
    (offset : NumberTheory.IntegerPoint3) (path : (runtimeInto (model := model) offset refs).Path) :
    PowerSpaceFits modulusWidth (runtimeInto (model := model) offset refs) path := by
  let beforeChecks := LatticeCandidateDistancePrefix.candidateDistancePrefixInto (model := model)
    offset refs.distance
  let range := LatticeNearTargetScale.scaleInto (model := model) refs.nearTarget
  let exponent := LatticeCandidateExponent.candidateExponentInto (model := model) refs.exponent
  let power := LatticeCandidatePowerMachine.runtimeInto (model := model) refs.power
  let selected := LatticeCandidateSelector.candidateSelectorInto (model := model) refs.selector
  have prefixBound := powerSpaceFits_of_noAllocation modulusWidth beforeChecks path.1
    (LatticeCandidateDistancePrefix.candidateDistancePrefixInto_resident_le
      offset refs.distance path.1)
    (LatticeCandidateDistancePrefix.candidateDistancePrefixInto_auxiliary_le
      offset refs.distance path.1)
  have rangeBound := powerSpaceFits_of_noAllocation modulusWidth range path.2.1
    (LatticeNearTargetScale.scaleInto_resident_le refs.nearTarget path.2.1)
    (LatticeNearTargetScale.scaleInto_auxiliary_le refs.nearTarget path.2.1)
  have exponentBound := powerSpaceFits_of_noAllocation modulusWidth exponent path.2.2.1
    (LatticeCandidateExponent.candidateExponentInto_resident_le refs.exponent path.2.2.1)
    (LatticeCandidateExponent.candidateExponentInto_auxiliary_le refs.exponent path.2.2.1)
  have powerBound := LatticeCandidatePowerMachine.runtimeInto_space_le refs.power path.2.2.2.1
  have selectedBound := powerSpaceFits_of_noAllocation modulusWidth selected path.2.2.2.2
    (LatticeCandidateSelector.candidateSelectorInto_resident_le refs.selector path.2.2.2.2)
    (LatticeCandidateSelector.candidateSelectorInto_auxiliary_le refs.selector path.2.2.2.2)
  have checked := PowerSpaceFits.seq power selected path.2.2.2 powerBound selectedBound
  have exponentChecked := PowerSpaceFits.seq exponent (power.seq selected) path.2.2
    exponentBound checked
  have rangeChecked := PowerSpaceFits.seq range (exponent.seq (power.seq selected)) path.2
    rangeBound exponentChecked
  exact PowerSpaceFits.seq beforeChecks (range.seq (exponent.seq (power.seq selected))) path
    prefixBound rangeChecked

end LatticeCandidateSlotMachine

namespace LatticeCandidateScan

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {coordinateWidth modulusWidth : Nat}

private lemma runtimeOffsets_space_le
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (items : List NumberTheory.IntegerPoint3)
    (path : (runtimeOffsets (model := model) refs items).Path) :
    PowerSpaceFits modulusWidth (runtimeOffsets (model := model) refs items) path := by
  induction items with
  | nil =>
    exact powerSpaceFits_of_noAllocation modulusWidth (.id ctx) path
      (Circuit.peakResidentSpace_id path).le (Circuit.peakAuxiliarySpace_id path).le
  | cons offset tail ih =>
    exact PowerSpaceFits.seq _ _ path
      (LatticeCandidateSlotMachine.runtimeInto_space_le refs offset path.1) (ih path.2)

/-- Every runtime offset reuses the common native power capacity. -/
private lemma runtimeInto_space_le
    (refs : LatticeCandidateSlotMachine.Refs ctx coordinateWidth modulusWidth)
    (path : (runtimeInto (model := model) refs).Path) :
    PowerSpaceFits modulusWidth (runtimeInto (model := model) refs) path :=
  runtimeOffsets_space_le refs offsets.toList path

end LatticeCandidateScan

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical
