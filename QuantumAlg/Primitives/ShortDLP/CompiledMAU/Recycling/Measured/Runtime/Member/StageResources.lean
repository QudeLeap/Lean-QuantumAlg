/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Arithmetic
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Scoped.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Inputs.Resources
import all QuantumAlg.Core.Execution.Trace.Boundary
import Lean.Elab.Tactic.Omega
import all QuantumAlg.Core.Execution.Trace.Composition

/-! # Resources of the actual second-stream schedule and its paid scope -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

open Execution Execution.Instrument ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev MemberCtx := Stage.StageCtx caller noQuantum m ell width
private abbrev ResourceCtx := Inputs.Ctx (MemberCtx caller noQuantum m ell width) width

section General

variable (modulus : CInputRef caller (.unsignedWord (width + 1)))

/-- The retained inverse frame uses the same paid size at each reversed index. -/
lemma second_suffix_size (remaining position : Nat) (bounded : position + remaining ≤ ell) :
    (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).size ≤ Stream.suffixSizeBound width remaining position := by
  induction remaining generalizing position with
  | zero => exact le_rfl
  | succ remaining ih =>
      let index : Fin ell := ⟨position, by omega⟩
      have head := Stage.programIn_size caller noQuantum m ell width
        (Inputs.extension (width := width)) true (secondCell caller noQuantum m ell width)
        (inverseRead caller noQuantum m ell width)
        (Inputs.input (Stream.input caller noQuantum m ell width modulus)) index
      have rest := ih (position + 1) (by omega)
      let stageCode := secondStage caller noQuantum m ell width modulus
      let headCode := stageCode index
      let restCode := Stream.suffixOf stageCode remaining (position + 1) (by omega)
      change headCode.size ≤ Stream.paidSize width + 6 * position + 18 at head
      change 1 + headCode.size + restCode.size ≤
        1 + ((Stream.paidSize width + 19) + 6 * position +
          Stream.sumBound (fun current => (Stream.paidSize width + 19) + 6 * current)
            remaining (position + 1))
      change restCode.size ≤ 1 + Stream.sumBound
        (fun current => (Stream.paidSize width + 19) + 6 * current)
          remaining (position + 1) at rest
      omega

/-- No extra feedback window or slot is introduced around the second stream. -/
lemma second_suffix_quantumTime (remaining position : Nat) (bounded : position + remaining ≤ ell)
    (path : (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).Path) :
    (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).quantumTime path ≤
      Stream.sumBound (Stream.stageTimeBound width) remaining position := by
  induction remaining generalizing position with
  | zero => exact (Circuit.quantumTime_id _ path).le
  | succ remaining ih =>
      have head := Stage.programIn_quantumTime caller noQuantum m ell width
        (Inputs.extension (width := width)) true (secondCell caller noQuantum m ell width)
        (inverseRead caller noQuantum m ell width)
        (Inputs.input (Stream.input caller noQuantum m ell width modulus))
        ⟨position, by omega⟩ path.1
      exact Nat.add_le_add head (ih (position + 1) (by omega) path.2)

/-- The peak includes the original bank, inverse frame and the real native Power scratch. -/
lemma second_suffix_resident (remaining position : Nat) (bounded : position + remaining ≤ ell)
    (path : (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).Path) :
    (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).peakResidentSpace path ≤
      Stage.extraSpace width + (ResourceCtx caller noQuantum m ell width).residentSpace := by
  induction remaining generalizing position with
  | zero =>
      exact (Circuit.peakResidentSpace_id path).le.trans (fun _ => Nat.le_add_left _ _)
  | succ remaining ih =>
      have head := Stage.programIn_resident caller noQuantum m ell width
        (Inputs.extension (width := width)) true (secondCell caller noQuantum m ell width)
        (inverseRead caller noQuantum m ell width)
        (Inputs.input (Stream.input caller noQuantum m ell width modulus))
        ⟨position, by omega⟩ path.1
      have rest := ih (position + 1) (by omega) path.2
      exact (Circuit.peakResidentSpace_seq _ _ path).trans_le (SpacePool.max_le head rest)

/-- All auxiliary roles in the second-stream context are retained by the same peak. -/
lemma second_suffix_auxiliary (remaining position : Nat) (bounded : position + remaining ≤ ell)
    (path : (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).Path) :
    (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      remaining position bounded).peakAuxiliarySpace path ≤
      Stage.extraSpace width + (ResourceCtx caller noQuantum m ell width).auxiliarySpace := by
  induction remaining generalizing position with
  | zero =>
      exact (Circuit.peakAuxiliarySpace_id path).le.trans (fun _ => Nat.le_add_left _ _)
  | succ remaining ih =>
      have head := Stage.programIn_auxiliary caller noQuantum m ell width
        (Inputs.extension (width := width)) true (secondCell caller noQuantum m ell width)
        (inverseRead caller noQuantum m ell width)
        (Inputs.input (Stream.input caller noQuantum m ell width modulus))
        ⟨position, by omega⟩ path.1
      have rest := ih (position + 1) (by omega) path.2
      exact (Circuit.peakAuxiliarySpace_seq _ _ path).trans_le (SpacePool.max_le head rest)

/-- The complete member charges the two streams, paid inverse producer and scope nodes. -/
lemma member_size (generator target : CInputRef caller (.unsignedWord width)) :
    (program caller noQuantum m ell width generator target modulus).size ≤
      124 + Stream.suffixSizeBound width (ell + m) 0 + Stream.suffixSizeBound width ell 0 := by
  have first := Stream.suffix_size caller noQuantum m ell width generator modulus
    (ell + m) 0 (by simp)
  have last := second_suffix_size caller noQuantum m ell width modulus ell 0 (by simp)
  have producer := Inputs.body_size
    (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus)
  change 1 + (Stream.suffix caller noQuantum m ell width generator modulus
      (ell + m) 0 (by simp)).size +
    (1 + (1 + (1 +
      (1 + (Inputs.body (Stream.input caller noQuantum m ell width target)
          (Stream.input caller noQuantum m ell width modulus)).size +
        (Stream.suffixOf (secondStage caller noQuantum m ell width modulus)
      ell 0 (by simp)).size)))) ≤ _
  omega

end General

/-- The inverse frame stays live through both sequential scratch lifetimes inside it. -/
def memberScratchSpace (width : Nat) : SpacePool .quantum :=
  Inputs.privateSpace width + SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width)

private lemma scope_resident {ctx : RuntimeCtx .quantum} {w : Nat}
    (body : Circuit model (Inputs.Ctx ctx w) (Inputs.Ctx ctx w))
    (path : (Inputs.scope ctx w body).Path) :
    (Inputs.scope ctx w body).peakResidentSpace path = body.peakResidentSpace path := by
  have bit : (Inputs.InvCtx ctx w).residentSpace ≤ (Inputs.Ctx ctx w).residentSpace := by
    change _ ≤ ((Inputs.InvCtx ctx w).addWorkspace _ .bit _).residentSpace
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_self
  have word : (Inputs.WordCtx ctx w).residentSpace ≤ (Inputs.InvCtx ctx w).residentSpace := by
    change _ ≤ ((Inputs.WordCtx ctx w).addWorkspace _ (.unsignedWord w) _).residentSpace
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_self
  have outer : ctx.residentSpace ≤ (Inputs.WordCtx ctx w).residentSpace := by
    change _ ≤ (ctx.addWorkspace _ (.unsignedWord w) _).residentSpace
    rw [RuntimeCtx.residentSpace_addWorkspace]
    exact le_add_self
  have inner := body.input_residentSpace_le_peak path
  let wordCtx := Inputs.WordCtx ctx w
  let invCtx := Inputs.InvCtx ctx w
  let bitScope := Circuit.workspace (model := model) invCtx invCtx.canonicalFreshKey .bit
    invCtx.canonicalFreshKey_fresh body
  let wordScope := Circuit.workspace (model := model) wordCtx wordCtx.canonicalFreshKey
    (.unsignedWord w) wordCtx.canonicalFreshKey_fresh bitScope
  have bitEq : bitScope.peakResidentSpace path = body.peakResidentSpace path :=
    (Circuit.peakResidentSpace_workspace (model := model) invCtx.canonicalFreshKey
      .bit invCtx.canonicalFreshKey_fresh body path).trans
      (SpacePool.max_eq_right (bit.trans inner))
  have wordEq : wordScope.peakResidentSpace path = body.peakResidentSpace path :=
    (Circuit.peakResidentSpace_workspace (model := model) wordCtx.canonicalFreshKey
      (.unsignedWord w) wordCtx.canonicalFreshKey_fresh bitScope path).trans
      ((congrArg (SpacePool.max wordCtx.residentSpace) bitEq).trans
        (SpacePool.max_eq_right (word.trans (bit.trans inner))))
  exact (Circuit.peakResidentSpace_workspace (model := model) ctx.canonicalFreshKey
    (.unsignedWord w) ctx.canonicalFreshKey_fresh wordScope path).trans
    ((congrArg (SpacePool.max ctx.residentSpace) wordEq).trans
      (SpacePool.max_eq_right (outer.trans (word.trans (bit.trans inner)))))

private lemma scope_auxiliary {ctx : RuntimeCtx .quantum} {w : Nat}
    (body : Circuit model (Inputs.Ctx ctx w) (Inputs.Ctx ctx w))
    (path : (Inputs.scope ctx w body).Path) :
    (Inputs.scope ctx w body).peakAuxiliarySpace path = body.peakAuxiliarySpace path := by
  have bit : (Inputs.InvCtx ctx w).auxiliarySpace ≤ (Inputs.Ctx ctx w).auxiliarySpace := by
    change _ ≤ ((Inputs.InvCtx ctx w).addWorkspace _ .bit _).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_self
  have word :
      (Inputs.WordCtx ctx w).auxiliarySpace ≤ (Inputs.InvCtx ctx w).auxiliarySpace := by
    change _ ≤ ((Inputs.WordCtx ctx w).addWorkspace _ (.unsignedWord w) _).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_self
  have outer : ctx.auxiliarySpace ≤ (Inputs.WordCtx ctx w).auxiliarySpace := by
    change _ ≤ (ctx.addWorkspace _ (.unsignedWord w) _).auxiliarySpace
    rw [RuntimeCtx.auxiliarySpace_addWorkspace]
    exact le_add_self
  have inner := body.input_auxiliarySpace_le_peak path
  let wordCtx := Inputs.WordCtx ctx w
  let invCtx := Inputs.InvCtx ctx w
  let bitScope := Circuit.workspace (model := model) invCtx invCtx.canonicalFreshKey .bit
    invCtx.canonicalFreshKey_fresh body
  let wordScope := Circuit.workspace (model := model) wordCtx wordCtx.canonicalFreshKey
    (.unsignedWord w) wordCtx.canonicalFreshKey_fresh bitScope
  have bitEq : bitScope.peakAuxiliarySpace path = body.peakAuxiliarySpace path :=
    (Circuit.peakAuxiliarySpace_workspace (model := model) invCtx.canonicalFreshKey
      .bit invCtx.canonicalFreshKey_fresh body path).trans
      (SpacePool.max_eq_right (bit.trans inner))
  have wordEq : wordScope.peakAuxiliarySpace path = body.peakAuxiliarySpace path :=
    (Circuit.peakAuxiliarySpace_workspace (model := model) wordCtx.canonicalFreshKey
      (.unsignedWord w) wordCtx.canonicalFreshKey_fresh bitScope path).trans
      ((congrArg (SpacePool.max wordCtx.auxiliarySpace) bitEq).trans
        (SpacePool.max_eq_right (word.trans (bit.trans inner))))
  exact (Circuit.peakAuxiliarySpace_workspace (model := model) ctx.canonicalFreshKey
    (.unsignedWord w) ctx.canonicalFreshKey_fresh wordScope path).trans
    ((congrArg (SpacePool.max ctx.auxiliarySpace) wordEq).trans
      (SpacePool.max_eq_right (outer.trans (word.trans (bit.trans inner)))))

section Space

variable (generator target : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))

/-- The real complete member retains the original physical bank throughout both streams. -/
lemma member_resident
    (path : (program caller noQuantum m ell width generator target modulus).Path) :
    (program caller noQuantum m ell width generator target modulus).peakResidentSpace path ≤
      memberScratchSpace width +
      (MemberCtx caller noQuantum m ell width).residentSpace := by
  let outer := MemberCtx caller noQuantum m ell width
  let inner := ResourceCtx caller noQuantum m ell width
  let start := Stream.program caller noQuantum m ell width generator modulus
  let inverseCode := prepareInverse caller noQuantum m ell width target modulus
  let finish := secondStream caller noQuantum m ell width modulus
  have first := Stream.suffix_resident caller noQuantum m ell width generator modulus
    (ell + m) 0 (by simp) path.1
  have preparing := Inputs.body_resident (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) path.2.1
  have second := second_suffix_resident caller noQuantum m ell width modulus ell 0 (by simp)
    path.2.2
  have active : (inverseCode.seq finish).peakResidentSpace path.2 ≤
      SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width) + inner.residentSpace := by
    refine (Circuit.peakResidentSpace_seq inverseCode finish path.2).trans_le ?_
    exact SpacePool.max_le
      (preparing.trans (fun axis => Nat.add_le_add_right (SpacePool.le_max_left _ _ axis) _))
      (second.trans (fun axis => Nat.add_le_add_right (SpacePool.le_max_right _ _ axis) _))
  have shape : SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width) +
      inner.residentSpace = memberScratchSpace width + outer.residentSpace := by
    change SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width) +
      (Inputs.Ctx outer width).residentSpace = _
    rw [Inputs.context_resident]
    simp only [memberScratchSpace, add_comm, add_left_comm]
  have floor : Stage.extraSpace width ≤ memberScratchSpace width :=
    (SpacePool.le_max_right _ _).trans (fun _ => Nat.le_add_left _ _)
  let next := Inputs.scope outer width (inverseCode.seq finish)
  refine (Circuit.peakResidentSpace_seq start next path).trans_le ?_
  apply SpacePool.max_le (first.trans (fun axis => Nat.add_le_add_right (floor axis) _))
  exact (scope_resident (inverseCode.seq finish) path.2).trans_le (active.trans_eq shape)

/-- No workspace role is lost when the two actual stream peaks are combined. -/
lemma member_auxiliary
    (path : (program caller noQuantum m ell width generator target modulus).Path) :
    (program caller noQuantum m ell width generator target modulus).peakAuxiliarySpace path ≤
      memberScratchSpace width +
      (MemberCtx caller noQuantum m ell width).auxiliarySpace := by
  let outer := MemberCtx caller noQuantum m ell width
  let inner := ResourceCtx caller noQuantum m ell width
  let start := Stream.program caller noQuantum m ell width generator modulus
  let inverseCode := prepareInverse caller noQuantum m ell width target modulus
  let finish := secondStream caller noQuantum m ell width modulus
  have first := Stream.suffix_auxiliary caller noQuantum m ell width generator modulus
    (ell + m) 0 (by simp) path.1
  have preparing := Inputs.body_auxiliary (Stream.input caller noQuantum m ell width target)
    (Stream.input caller noQuantum m ell width modulus) path.2.1
  have second := second_suffix_auxiliary caller noQuantum m ell width modulus ell 0 (by simp)
    path.2.2
  have active : (inverseCode.seq finish).peakAuxiliarySpace path.2 ≤
      SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width) +
        inner.auxiliarySpace := by
    refine (Circuit.peakAuxiliarySpace_seq inverseCode finish path.2).trans_le ?_
    exact SpacePool.max_le
      (preparing.trans (fun axis => Nat.add_le_add_right (SpacePool.le_max_left _ _ axis) _))
      (second.trans (fun axis => Nat.add_le_add_right (SpacePool.le_max_right _ _ axis) _))
  have shape : SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width) +
      inner.auxiliarySpace = memberScratchSpace width + outer.auxiliarySpace := by
    change SpacePool.max (Inputs.scratchSpace width) (Stage.extraSpace width) +
      (Inputs.Ctx outer width).auxiliarySpace = _
    rw [Inputs.context_auxiliary]
    simp only [memberScratchSpace, add_comm, add_left_comm]
  have floor : Stage.extraSpace width ≤ memberScratchSpace width :=
    (SpacePool.le_max_right _ _).trans (fun _ => Nat.le_add_left _ _)
  let next := Inputs.scope outer width (inverseCode.seq finish)
  refine (Circuit.peakAuxiliarySpace_seq start next path).trans_le ?_
  apply SpacePool.max_le (first.trans (fun axis => Nat.add_le_add_right (floor axis) _))
  exact (scope_auxiliary (inverseCode.seq finish) path.2).trans_le (active.trans_eq shape)

end Space

private lemma second_suffix_odd_empty (position : Nat) :
    Stream.OddBounds (width + 1) ell 0 position [] 0 := by
  simp [Stream.OddBounds, Stream.suffixOddPool, Stream.suffixOddTime,
    Measured.Resources.feedbackWork, Stream.sumBound,
    MAU.Addition.Gidney.Measured.Runtime.Reduction.quantumEvents,
    MAU.Addition.Gidney.Measured.Runtime.Reduction.classicalOperations]

private lemma second_suffix_odd_seq {ctx : RuntimeCtx .quantum} {environment : model.Environment}
    {First Last : Type} [Fintype First] [Fintype Last]
    {front back : Circuit model ctx ctx}
    (head : RecordedInstrument front First environment)
    (tail : RecordedInstrument back Last environment)
    (large : 5 ≤ width + 1) (remaining : Nat) (current : Fin ell)
    (before : Store ctx × model.HiddenState) (a : First) (b : Last)
    (first : head.operator before a = 0 ∨
      Stage.OddBounds (width + 1) current.rev.val current.val
        (front.eventTrace (head.record before a).2) (front.quantumTime (head.record before a).2))
    (last : tail.operator (head.record before a).1 b = 0 ∨
      Stream.OddBounds (width + 1) ell remaining (current.val + 1)
        (back.eventTrace (tail.record (head.record before a).1 b).2)
        (back.quantumTime (tail.record (head.record before a).1 b).2)) :
    (head.seq tail).operator before (a, b) = 0 ∨
      Stream.OddBounds (width + 1) ell (remaining + 1) current.val
        ((front.seq back).eventTrace ((head.seq tail).record before (a, b)).2)
        ((front.seq back).quantumTime ((head.seq tail).record before (a, b)).2) := by
  exact Stream.odd_composition (R := ctx.register) (width + 1) ell remaining large current
    (head.operator before a) (tail.operator (head.record before a).1 b) _ _ _ _ first last

private lemma odd_current_lt {position remaining slots : Nat}
    (bounded : position + (remaining + 1) ≤ slots) : position < slots := by omega

private lemma odd_tail_fit {position remaining slots : Nat}
    (bounded : position + (remaining + 1) ≤ slots) : position + 1 + remaining ≤ slots := by omega

private lemma suffix_odd_of {ctx : RuntimeCtx .quantum}
    (stage : Fin ell → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (stage index) environment)
    (admitted : Store ctx × model.HiddenState → Prop)
    (large : 5 ≤ width + 1)
    (keeps : ∀ index,
      let head := instrument index
      let : Fintype head.1 := head.2.1
      ∀ before label, admitted before → admitted (head.2.2.record before label).1)
    (pays : ∀ index,
      let head := instrument index
      let : Fintype head.1 := head.2.1
      ∀ before label, admitted before → head.2.2.operator before label = 0 ∨
        Stage.OddBounds (width + 1) index.rev.val index.val
          ((stage index).eventTrace (head.2.2.record before label).2)
          ((stage index).quantumTime (head.2.2.record before label).2)) :
    ∀ (remaining position : Nat) (bounded : position + remaining ≤ ell),
      let code := Stream.suffixOf stage remaining position bounded
      let selected := Stream.suffixActualOf stage environment instrument remaining position bounded
      let : Fintype selected.1 := selected.2.1
      ∀ before label, admitted before →
        selected.2.2.operator before label = 0 ∨
          Stream.OddBounds (width + 1) ell remaining position
            (code.eventTrace (selected.2.2.record before label).2)
            (code.quantumTime (selected.2.2.record before label).2) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position bounded code selected _ before label legal
      exact Or.inr (second_suffix_odd_empty ell width position)
  | succ remaining ih =>
      intro position bounded code selected _ before label legal
      let current : Fin ell := ⟨position, odd_current_lt bounded⟩
      let tailFit := odd_tail_fit bounded
      let head := instrument current
      let tail := Stream.suffixActualOf stage environment instrument remaining
        (position + 1) tailFit
      let : Fintype head.1 := head.2.1
      let : Fintype tail.1 := tail.2.1
      let after := (head.2.2.record before label.1).1
      have first := pays current before label.1 legal
      have kept := keeps current before label.1 legal
      have last := ih (position + 1) tailFit after label.2 kept
      exact second_suffix_odd_seq ell width head.2.2 tail.2.2 large remaining current
        before label.1 label.2 first last

/-- Every nonzero actual second-stream record pays the original odd-domain resource bound. -/
lemma second_suffix_odd (modulus : CInputRef caller (.unsignedWord (width + 2)))
    (environment : model.Environment) (large : 5 ≤ width + 1) (remaining : Nat) :
    ∀ position (bounded : position + remaining ≤ ell)
      (store : Store (ResourceCtx caller noQuantum m ell (width + 1))),
    let readModulus := Inputs.input (Stream.input caller noQuantum m ell (width + 1) modulus)
    0 < (store.read readModulus).toNat →
    (store.read readModulus).toNat < 2 ^ (width + 1) →
    (BitVec.ofNat (width + 1) (store.read readModulus).toNat).getLsbD 0 = true →
    let code := Stream.suffixOf (secondStage caller noQuantum m ell (width + 1) modulus)
      remaining position bounded
    let chosen := secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
      remaining position bounded
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      Stream.OddBounds (width + 1) ell remaining position
        (code.eventTrace (chosen.2.2.record (store, hidden) outcome).2)
        (code.quantumTime (chosen.2.2.record (store, hidden) outcome).2) := by
  intro position bounded store readModulus positive strict odd code chosen hidden outcome
  let admitted (entry : Store (ResourceCtx caller noQuantum m ell (width + 1)) ×
      model.HiddenState) :=
    0 < (entry.1.read readModulus).toNat ∧
      (entry.1.read readModulus).toNat < 2 ^ (width + 1) ∧
      (BitVec.ofNat (width + 1) (entry.1.read readModulus).toNat).getLsbD 0 = true
  refine suffix_odd_of ell width (secondStage caller noQuantum m ell (width + 1) modulus)
    environment (fun index => secondStageActual caller noQuantum m ell (width + 1) modulus index
      environment) admitted large ?_ ?_ remaining position bounded (store, hidden) outcome
    ⟨positive, strict, odd⟩
  · intro index head _ before label legal
    have same := congrArg CShape.Value.toNat
      (second_stage_reads caller noQuantum m ell width modulus index environment before label).2
    exact ⟨legal.1.trans_eq same.symm, same.trans_lt legal.2.1,
      (congrArg (fun value : Nat => (BitVec.ofNat (width + 1) value).getLsbD 0) same).trans
        legal.2.2⟩
  · intro index head _ before label legal
    exact Stage.positive_odd_bounds_in caller noQuantum m ell width true
      (secondCell caller noQuantum m ell (width + 1))
      (inverseRead caller noQuantum m ell (width + 1)) readModulus index environment
      large before.1 legal.1 legal.2.1 legal.2.2 before.2 label

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
