/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Execution
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Resources
import all QuantumAlg.Components.Classical.Modular.Reduce.Native.Resources
import all QuantumAlg.Components.Classical.NumberTheory.Checked.Native.Shared.Size
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Paid instructions, zero quantum duration and actual sequential scratch lifetimes -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
noncomputable section
open Execution ClassicalRoutines.Modular ClassicalRoutines.NumberTheory.Checked
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open MAU.Multiplication.Gidney.Measured.Runtime
attribute [local instance] Classical.decEq
variable {ctx : RuntimeCtx .quantum} {width : Nat}

def scratchSpace (w : Nat) : SpacePool .quantum :=
  SpacePool.max (SpacePool.ofShape (Reduce.Native.divisionShape w w)) (Prepared.producerSpace w)

def privateSpace (w : Nat) : SpacePool .quantum :=
  SpacePool.ofShape (.unsignedWord w) + SpacePool.ofShape (.unsignedWord w) +
    SpacePool.ofShape .bit

lemma privateSpace_eq (w : Nat) : privateSpace w = SpacePool.ofShape (.bits (2 * w + 1)) := by
  funext axis
  cases axis <;> simp [privateSpace, SpacePool.ofShape, CShape.bitWidth]; omega

lemma context_resident : (Ctx ctx width).residentSpace = privateSpace width +
  ctx.residentSpace := by
  unfold Ctx Prepared.preparedCtx Prepared.inverseCtx Row.weightCtx
  rw [RuntimeCtx.residentSpace_addWorkspace, RuntimeCtx.residentSpace_addWorkspace,
    RuntimeCtx.residentSpace_addWorkspace]
  funext axis
  simp [privateSpace, add_comm, add_left_comm]
lemma scratchSpace_eq (w : Nat) : scratchSpace w = Prepared.producerSpace w := by
  unfold scratchSpace
  apply SpacePool.max_eq_right
  rw [Prepared.producerSpace_eq_bits]
  intro axis
  cases axis <;> simp [Reduce.Native.divisionShape, SpacePool.ofShape, CShape.bitWidth]; omega
lemma body_resident (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (body base modulus).Path) :
    (body base modulus).peakResidentSpace path ≤ scratchSpace width + (Ctx ctx
      width).residentSpace := by
  have first := Reduce.Native.reduceWord_resident (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus)
    (canonical (ctx := ctx) (width := width)) path.1
  have last := Native.Shared.withCheckedInverse_resident_le (model := Model)
    (ctx := Ctx ctx width) (width := width) (input modulus)
    (canonicalRead (ctx := ctx) (width := width))
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width)) path.2
  change _ ≤ Prepared.producerSpace width + (Ctx ctx width).residentSpace at last
  have peak := Circuit.peakResidentSpace_seq
    (Reduce.Native.reduceWord (model := Model) (ctx := Ctx ctx width)
      (sourceWidth := width) (width := width) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width)))
    (Native.Shared.withCheckedInverse (model := Model) (ctx := Ctx ctx width) (width := width)
      (canonicalRead (ctx := ctx) (width := width)) (input modulus)
      (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))) path
  refine peak.trans_le (SpacePool.max_le ?_ ?_)
  · refine first.le.trans ?_
    intro axis
    exact Nat.add_le_add_right (Nat.le_max_left _ _) _
  · refine last.trans ?_
    intro axis
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _

lemma program_resident (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    (program base modulus).peakResidentSpace path ≤ scratchSpace width + (Ctx ctx
      width).residentSpace := by
  have bit : (InvCtx ctx width).residentSpace ≤ (Ctx ctx width).residentSpace := by
    change _ ≤ ((InvCtx ctx width).addWorkspace _ .bit _).residentSpace
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_self
  have word : (WordCtx ctx width).residentSpace ≤ (InvCtx ctx width).residentSpace := by
    change _ ≤ ((WordCtx ctx width).addWorkspace _ (.unsignedWord width) _).residentSpace
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_self
  have outer : ctx.residentSpace ≤ (WordCtx ctx width).residentSpace := by
    change _ ≤ (ctx.addWorkspace _ (.unsignedWord width) _).residentSpace
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_self
  have live : (Ctx ctx width).residentSpace ≤ scratchSpace width + (Ctx ctx width).residentSpace :=
    le_add_self
  let tail : Circuit Model (InvCtx ctx width) (InvCtx ctx width) :=
    .workspace (model := Model) (InvCtx ctx width) (InvCtx ctx width).canonicalFreshKey .bit
      (InvCtx ctx width).canonicalFreshKey_fresh (body base modulus)
  let middle : Circuit Model (WordCtx ctx width) (WordCtx ctx width) :=
    .workspace (model := Model) (WordCtx ctx width) (WordCtx ctx width).canonicalFreshKey
      (.unsignedWord width)
      (WordCtx ctx width).canonicalFreshKey_fresh tail
  have lastPeak := Circuit.peakResidentSpace_workspace (model := Model)
    (ctx := InvCtx ctx width) (InvCtx ctx width).canonicalFreshKey .bit
    (InvCtx ctx width).canonicalFreshKey_fresh (body base modulus) path
  have innerPeak := Circuit.peakResidentSpace_workspace (model := Model)
    (ctx := WordCtx ctx width) (WordCtx ctx width).canonicalFreshKey (.unsignedWord width)
    (WordCtx ctx width).canonicalFreshKey_fresh tail path
  have outerPeak := Circuit.peakResidentSpace_workspace (model := Model) (ctx := ctx)
    ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh middle path
  have complete := outerPeak.trans
    ((congrArg (SpacePool.max ctx.residentSpace) innerPeak).trans
      (congrArg (fun value => SpacePool.max ctx.residentSpace
        (SpacePool.max (WordCtx ctx width).residentSpace value)) lastPeak))
  refine complete.trans_le ?_
  exact SpacePool.max_le (outer.trans (word.trans (bit.trans live)))
    (SpacePool.max_le (word.trans (bit.trans live))
      (SpacePool.max_le (bit.trans live) (body_resident base modulus path)))
lemma body_auxiliary (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (body base modulus).Path) :
    (body base modulus).peakAuxiliarySpace path ≤ scratchSpace width + (Ctx ctx
      width).auxiliarySpace := by
  have first := Reduce.Native.reduceWord_auxiliary (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus)
    (canonical (ctx := ctx) (width := width)) path.1
  have last := Native.Shared.withCheckedInverse_auxiliary_le (model := Model)
    (ctx := Ctx ctx width) (width := width) (input modulus)
    (canonicalRead (ctx := ctx) (width := width))
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width)) path.2
  change _ ≤ Prepared.producerSpace width + (Ctx ctx width).auxiliarySpace at last
  have peak := Circuit.peakAuxiliarySpace_seq
    (Reduce.Native.reduceWord (model := Model) (ctx := Ctx ctx width)
      (sourceWidth := width) (width := width) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width)))
    (Native.Shared.withCheckedInverse (model := Model) (ctx := Ctx ctx width) (width := width)
      (canonicalRead (ctx := ctx) (width := width)) (input modulus)
      (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))) path
  refine peak.trans_le (SpacePool.max_le ?_ ?_)
  · refine first.le.trans ?_
    intro axis
    exact Nat.add_le_add_right (Nat.le_max_left _ _) _
  · refine last.trans ?_
    intro axis
    exact Nat.add_le_add_right (Nat.le_max_right _ _) _

lemma program_auxiliary (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    (program base modulus).peakAuxiliarySpace path ≤ scratchSpace width + (Ctx ctx
      width).auxiliarySpace := by
  have bit : (InvCtx ctx width).auxiliarySpace ≤ (Ctx ctx width).auxiliarySpace := by
    change _ ≤ ((InvCtx ctx width).addWorkspace _ .bit _).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_self
  have word : (WordCtx ctx width).auxiliarySpace ≤ (InvCtx ctx width).auxiliarySpace := by
    change _ ≤ ((WordCtx ctx width).addWorkspace _ (.unsignedWord width) _).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_self
  have outer : ctx.auxiliarySpace ≤ (WordCtx ctx width).auxiliarySpace := by
    change _ ≤ (ctx.addWorkspace _ (.unsignedWord width) _).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_self
  have live : (Ctx ctx width).auxiliarySpace ≤
      scratchSpace width + (Ctx ctx width).auxiliarySpace :=
    le_add_self
  let tail : Circuit Model (InvCtx ctx width) (InvCtx ctx width) :=
    .workspace (model := Model) (InvCtx ctx width) (InvCtx ctx width).canonicalFreshKey .bit
      (InvCtx ctx width).canonicalFreshKey_fresh (body base modulus)
  let middle : Circuit Model (WordCtx ctx width) (WordCtx ctx width) :=
    .workspace (model := Model) (WordCtx ctx width) (WordCtx ctx width).canonicalFreshKey
      (.unsignedWord width)
      (WordCtx ctx width).canonicalFreshKey_fresh tail
  have lastPeak := Circuit.peakAuxiliarySpace_workspace (model := Model)
    (ctx := InvCtx ctx width) (InvCtx ctx width).canonicalFreshKey .bit
    (InvCtx ctx width).canonicalFreshKey_fresh (body base modulus) path
  have innerPeak := Circuit.peakAuxiliarySpace_workspace (model := Model)
    (ctx := WordCtx ctx width) (WordCtx ctx width).canonicalFreshKey (.unsignedWord width)
    (WordCtx ctx width).canonicalFreshKey_fresh tail path
  have outerPeak := Circuit.peakAuxiliarySpace_workspace (model := Model) (ctx := ctx)
    ctx.canonicalFreshKey (.unsignedWord width) ctx.canonicalFreshKey_fresh middle path
  have complete := outerPeak.trans
    ((congrArg (SpacePool.max ctx.auxiliarySpace) innerPeak).trans
      (congrArg (fun value => SpacePool.max ctx.auxiliarySpace
        (SpacePool.max (WordCtx ctx width).auxiliarySpace value)) lastPeak))
  refine complete.trans_le ?_
  exact SpacePool.max_le (outer.trans (word.trans (bit.trans live)))
    (SpacePool.max_le (word.trans (bit.trans live))
      (SpacePool.max_le (bit.trans live) (body_auxiliary base modulus path)))
lemma body_quantumDepth (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (body base modulus).Path) :
    (body base modulus).depth Resource.Event.quantumDuration path = 0 := by
  have first : (Reduce.Native.reduceWord (model := Model) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width))).depth Resource.Event.quantumDuration path.1 = 0 :=
    Reduce.Native.reduceWord_durationDepth (model := Model) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width)) Resource.Event.quantumDuration path.1
  have last := Native.Shared.withCheckedInverse_depth_zero (model := Model)
    (input modulus) (canonicalRead (ctx := ctx) (width := width))
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))
    Resource.Event.quantumDuration (fun _ => rfl) path.2
  have serial := Circuit.depth_seq
    (Reduce.Native.reduceWord (model := Model) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width)))
    (Native.Shared.withCheckedInverse (model := Model) (canonicalRead (ctx := ctx)
      (width := width)) (input modulus) (status (ctx := ctx) (width := width))
      (inverse (ctx := ctx) (width := width))) Resource.Event.quantumDuration path.1 path.2
  exact serial.trans (congrArg₂ Nat.add first last)

lemma program_quantumDepth (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    (program base modulus).depth Resource.Event.quantumDuration path = 0 := by
  have same : (program base modulus).depth Resource.Event.quantumDuration path =
      (body base modulus).depth Resource.Event.quantumDuration path := rfl
  exact same.trans (body_quantumDepth base modulus path)
lemma reduce_size (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (Reduce.Native.reduceWord (model := Model) (ctx := Ctx ctx width)
      (sourceWidth := width) (width := width) (input base) (input modulus)
      (canonical (ctx := ctx) (width := width))).size = 4 := rfl

lemma body_size (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (body base modulus).size = 119 := by
  change 1 + (Reduce.Native.reduceWord (model := Model) (input base) (input modulus)
    (canonical (ctx := ctx) (width := width))).size +
    (Native.Shared.withCheckedInverse (model := Model)
      (canonicalRead (ctx := ctx) (width := width)) (input modulus)
      (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))).size = 119
  rw [reduce_size, Native.Shared.withCheckedInverse_size]

lemma program_size (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) :
    (program base modulus).size = 122 := by
  change 1 + (1 + (1 + (body base modulus).size)) = 122
  rw [body_size]

lemma body_count (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (body base modulus).Path) :
    ((body base modulus).eventTrace path).length ≤ 30 * width + 74 := by
  have first := Reduce.Native.reduceWord_eventCount (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus)
    (canonical (ctx := ctx) (width := width)) path.1
  have last := Native.Shared.withCheckedInverse_card_le (model := Model) (ctx := Ctx ctx width)
    (width := width) (input modulus) (canonicalRead (ctx := ctx) (width := width))
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width)) path.2
  change ((Native.Shared.withCheckedInverse (model := Model)
    (canonicalRead (ctx := ctx) (width := width)) (input modulus)
    (status (ctx := ctx) (width := width)) (inverse (ctx := ctx) (width := width))).eventTrace
      path.2).length ≤ 30 * width + 72 at last
  change List.length (_ ++ _) ≤ _
  rw [List.length_append, first]
  omega

lemma program_count (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    ((program base modulus).eventTrace path).length ≤ 30 * width + 74 :=
  body_count base modulus path

lemma reduction_paid (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (before : Store (Ctx ctx width)) :
    ((Reduce.Native.reduceWord (model := Model) (input base) (input modulus) (canonical (ctx
      := ctx) (width := width))).eventTrace
      (reduced base modulus before).2).length = 2 :=
  Reduce.Native.reduceWord_eventCount (model := Model) (ctx := Ctx ctx width)
    (sourceWidth := width) (width := width) (input base) (input modulus) (canonical (ctx :=
      ctx) (width := width)) _

/-- The real classical subset is bounded by the same complete emitted event list. -/
lemma program_classical (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    MAU.Addition.Gidney.Measured.Runtime.Reduction.classicalOperations
      ((program base modulus).eventTrace path) ≤ 30 * width + 74 :=
  (Prepared.classical_le_length _).trans (program_count base modulus path)

/-- Persistent output words and status coexist with the maximum original producer scratch. -/
def extraSpace (width : Nat) : SpacePool .quantum := privateSpace width + scratchSpace width

lemma extraSpace_eq_bits : extraSpace width =
    SpacePool.ofShape (.bits (10 * width +
      9 * ClassicalRoutines.NumberTheory.Checked.SignedReduction.signedWidth width + 10)) := by
  rw [extraSpace, privateSpace_eq, scratchSpace_eq, Prepared.producerSpace_eq_bits]
  funext axis
  cases axis <;> simp [SpacePool.ofShape, CShape.bitWidth]; omega

lemma context_auxiliary : (Ctx ctx width).auxiliarySpace = privateSpace width +
    ctx.auxiliarySpace := by
  unfold Ctx Prepared.preparedCtx Prepared.inverseCtx Row.weightCtx
  rw [RuntimeCtx.auxiliarySpace_addWorkspace, RuntimeCtx.auxiliarySpace_addWorkspace,
    RuntimeCtx.auxiliarySpace_addWorkspace]
  funext axis
  simp [privateSpace, add_comm, add_left_comm]

/-- The same actual scope Path charges private cells and active scratch beside every old cell. -/
lemma program_resident_extra (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    (program base modulus).peakResidentSpace path ≤ extraSpace width + ctx.residentSpace := by
  have same : scratchSpace width + (Ctx ctx width).residentSpace =
      extraSpace width + ctx.residentSpace := by
    rw [context_resident]
    simp only [extraSpace, add_comm, add_left_comm]
  exact (program_resident base modulus path).trans_eq same

/-- Actual auxiliary ownership includes those same simultaneous private lifetimes. -/
lemma program_auxiliary_extra (base : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1))) (path : (program base modulus).Path) :
    (program base modulus).peakAuxiliarySpace path ≤ extraSpace width + ctx.auxiliarySpace := by
  have same : scratchSpace width + (Ctx ctx width).auxiliarySpace =
      extraSpace width + ctx.auxiliarySpace := by
    rw [context_auxiliary]
    simp only [extraSpace, add_comm, add_left_comm]
  exact (program_auxiliary base modulus path).trans_eq same

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs
