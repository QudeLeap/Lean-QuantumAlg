/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Resources
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.ResourceBounds

/-! # Actual chronological stream resources

Bounds retain all stored nodes, true typed paths and original paid banks. Sequential scratch
lifetimes use their maximum. General paths and strong odd supported paths remain distinct
[GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
noncomputable section
open Execution Execution.Instrument EncodedBit
open EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators
attribute [local instance] Classical.decEq

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

/-- A stored Power body is paid even when its public iterate count is zero. -/
def paidSize (width : Nat) : Nat :=
  if width = 0 then 1 else
    2 * (width * (MAC.rowSizeBound width + 1) + 1) + 6 * width + 146

/-- Chronological scalar allowances are sums, including all zero-bit suffix base cases. -/
def sumBound (cost : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | remaining + 1, position => cost position + sumBound cost remaining (position + 1)

/-- Pure summation retains all original triangular feedback opportunities. -/
lemma sumBound_affine (constant slope remaining position : Nat) :
    sumBound (fun current => constant + slope * current) remaining position =
      remaining * constant + slope * Measured.Resources.feedbackWork remaining position := by
  induction remaining generalizing position with
  | zero => simp [sumBound, Measured.Resources.feedbackWork]
  | succ remaining ih =>
      change (constant + slope * position) +
        sumBound (fun current => constant + slope * current) remaining (position + 1) = _
      rw [ih, Measured.Resources.measuredFeedbackWork_succ]
      simp only [Nat.succ_mul]
      ring

/-- The actual sequence nodes and final identity are retained in the stored bound. -/
def suffixSizeBound (width remaining position : Nat) : Nat :=
  1 + sumBound (fun current => (paidSize width + 19) + 6 * current) remaining position

/-- Every original native arithmetic path and serial Fredkin duration is retained. -/
def stageTimeBound (width position : Nat) : Nat :=
  (2 * width * (88 * width + 11) + 3 * width) + position + 3

/-- The general count includes every event, independently of its model quantum duration. -/
def stageCountBound (width bits position : Nat) : Nat :=
  2 * width * (90 * width + 14) + 3 * width +
    (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * (bits - (position + 1)))) +
    position + 4

/-- Actual paid classical operations retain the real reversed public power index. -/
def stageClassicalBound (width bits position : Nat) : Nat :=
  2 * width * (2 * width + 13) +
    (if width = 0 then 0 else 5 + (30 * width + 72) + (1 + 3 * (bits - (position + 1))))

/-- The actual whole suffix stores each Stage, each sequence and its final identity. -/
lemma suffix_size (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m) :
    (suffix caller noQuantum m ell width base modulus remaining position bounded).size ≤
      suffixSizeBound width remaining position := by
  induction remaining generalizing position with
  | zero => exact le_rfl
  | succ remaining ih =>
      have head := Stage.program_size caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) ⟨position, by omega⟩
      have tail := ih (position + 1) (by omega)
      change _ ≤ paidSize width + 6 * position + 18 at head
      change 1 + _ + _ ≤
        1 + ((paidSize width + 19) + 6 * position +
          sumBound (fun current => (paidSize width + 19) + 6 * current)
            remaining (position + 1))
      change _ ≤ 1 + sumBound _ remaining (position + 1) at tail
      simp only [suffix, suffixOn] at tail
      omega

/-- Sequential scratch lifetimes use their maximum beside the unchanged original resident bank. -/
lemma suffix_resident (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
    (path : (suffix caller noQuantum m ell width base modulus remaining position bounded).Path) :
    (suffix caller noQuantum m ell width base modulus remaining position bounded).peakResidentSpace
      path ≤ Stage.extraSpace width + (Ctx caller noQuantum m ell width).residentSpace := by
  induction remaining generalizing position with
  | zero =>
      exact (Circuit.peakResidentSpace_id path).le.trans (fun _ => Nat.le_add_left _ _)
  | succ remaining ih =>
      have head := Stage.program_resident caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) ⟨position, by omega⟩ path.1
      have tail := ih (position + 1) (by omega) path.2
      exact (Circuit.peakResidentSpace_seq _ _ path).trans_le (SpacePool.max_le head tail)

/-- Actual auxiliary scratch takes the same maximum while all original roles remain live. -/
lemma suffix_auxiliary (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
    (path : (suffix caller noQuantum m ell width base modulus remaining position bounded).Path) :
    (suffix caller noQuantum m ell width base modulus remaining position bounded).peakAuxiliarySpace
      path ≤ Stage.extraSpace width + (Ctx caller noQuantum m ell width).auxiliarySpace := by
  induction remaining generalizing position with
  | zero =>
      exact (Circuit.peakAuxiliarySpace_id path).le.trans (fun _ => Nat.le_add_left _ _)
  | succ remaining ih =>
      have head := Stage.program_auxiliary caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) ⟨position, by omega⟩ path.1
      have tail := ih (position + 1) (by omega) path.2
      exact (Circuit.peakAuxiliarySpace_seq _ _ path).trans_le (SpacePool.max_le head tail)

/-- Every complete typed path pays both MACs, serial swaps, feedback, H and actual readout. -/
lemma suffix_quantumTime (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
    (path : (suffix caller noQuantum m ell width base modulus remaining position bounded).Path) :
    (suffix caller noQuantum m ell width base modulus remaining position bounded).quantumTime
      path ≤ sumBound (stageTimeBound width) remaining position := by
  induction remaining generalizing position with
  | zero => exact (Circuit.quantumTime_id _ path).le
  | succ remaining ih =>
      have head := Stage.program_quantumTime caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) ⟨position, by omega⟩ path.1
      have tail := ih (position + 1) (by omega) path.2
      exact Nat.add_le_add head tail

/-- Quantum and classical event multiplicities are bounded on the very same actual typed path. -/
lemma suffix_count (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
    (path : (suffix caller noQuantum m ell width base modulus remaining position bounded).Path) :
    ((suffix caller noQuantum m ell width base modulus remaining position bounded).eventTrace
      path).length ≤ sumBound (stageCountBound width (ell + m)) remaining position := by
  induction remaining generalizing position with
  | zero => exact le_rfl
  | succ remaining ih =>
      have paid := Stage.program_count caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) ⟨position, by omega⟩ path.1
      have head := paid.trans_eq (show _ = stageCountBound width (ell + m) position from by
        simp only [stageCountBound, Fin.val_rev])
      have tail := ih (position + 1) (by omega) path.2
      change (List.length (_ ++ _)) ≤ _
      rw [List.length_append]
      exact Nat.add_le_add head tail

/-- Only actual returned records consume the sharper paid classical allowance. -/
lemma suffix_classical (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (remaining : Nat) : ∀ position (bounded : position + remaining ≤ ell + m),
    let chosen := suffixActual caller noQuantum m ell width base modulus environment
      remaining position bounded
    let : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalOperations
      ((suffix caller noQuantum m ell width base modulus remaining position bounded).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      sumBound (stageClassicalBound width (ell + m)) remaining position := by
  induction remaining with
  | zero =>
      intro position bounded chosen finite original outcome
      exact le_rfl
  | succ remaining ih =>
      intro position bounded chosen finite original outcome
      let head := Stage.actual caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width)
        (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
        (⟨position, by omega⟩ : Fin (ell + m)) environment
      let tail := suffixActual caller noQuantum m ell width base modulus environment
        remaining (position + 1) (by omega)
      let : Fintype head.1 := head.2.1
      let : Fintype tail.1 := tail.2.1
      have paid := Stage.program_classical caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) ⟨position, by omega⟩ environment original
        outcome.1
      have firstBound := paid.trans_eq
        (show _ = stageClassicalBound width (ell + m) position from by
          simp only [stageClassicalBound, Fin.val_rev])
      have lastBound := ih (position + 1) (by omega)
        (head.2.2.record original outcome.1).1 outcome.2
      change Reduction.classicalOperations (_ ++ _) ≤ _
      rw [Reduction.classicalOperations_append]
      exact Nat.add_le_add firstBound lastBound

/-- The stored-size recurrence has this independent scalar closed form. -/
lemma suffixSizeBound_eq (width remaining position : Nat) :
    suffixSizeBound width remaining position =
      1 + remaining * (paidSize width + 19) +
        6 * Measured.Resources.feedbackWork remaining position := by
  rw [suffixSizeBound, sumBound_affine]
  omega

/-- The quantum-time recurrence has this independent scalar closed form. -/
lemma sumBound_time (width remaining position : Nat) :
    sumBound (stageTimeBound width) remaining position =
      remaining * ((2 * width * (88 * width + 11) + 3 * width) + 3) +
        Measured.Resources.feedbackWork remaining position := by
  have cost : stageTimeBound width =
      fun position => ((2 * width * (88 * width + 11) + 3 * width) + 3) + 1 * position := by
    funext position
    dsimp only [stageTimeBound]
    omega
  exact (congrArg (fun cost => sumBound cost remaining position) cost).trans
    ((sumBound_affine _ 1 remaining position).trans (by simp only [Nat.one_mul]))

/-- The complete stored size retains every final identity node in the affine sum. -/
lemma program_size (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    (program caller noQuantum m ell width base modulus).size ≤
      1 + (ell + m) * (paidSize width + 19) + 6 * (ell + m).choose 2 := by
  change (suffix caller noQuantum m ell width base modulus (ell + m) 0 (by omega)).size ≤ _
  exact (suffix_size caller noQuantum m ell width base modulus (ell + m) 0 (by omega)).trans_eq
    ((suffixSizeBound_eq width (ell + m) 0).trans (by
      simp only [Measured.Resources.feedbackWork, Nat.mul_zero, Nat.zero_add]))

/-- The complete stream time keeps the genuine triangular feedback charge. -/
lemma program_quantumTime (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) :
    let fixed := program caller noQuantum m ell width base modulus
    ∀ path : fixed.Path, fixed.quantumTime path ≤
      (ell + m) * ((2 * width * (88 * width + 11) + 3 * width) + 3) +
        (ell + m).choose 2 := by
  intro fixed path
  exact (suffix_quantumTime caller noQuantum m ell width base modulus (ell + m) 0
    (by omega) path).trans_eq ((sumBound_time width (ell + m) 0).trans (by
      simp only [Measured.Resources.feedbackWork, Nat.mul_zero, Nat.zero_add]))

/-- Every individual event coordinate is controlled by the same complete typed trace. -/
lemma suffix_coordinate (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1)))
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
    (path : (suffix caller noQuantum m ell width base modulus remaining position bounded).Path)
    (event : Resource.Event model) :
    ResourcePool.count event (ResourcePool.ofList
      ((suffix caller noQuantum m ell width base modulus remaining position bounded).eventTrace
        path)) ≤ sumBound (stageCountBound width (ell + m)) remaining position :=
  (ResourcePool.count_ofList event _).trans_le ((List.count_le_length (a := event)).trans
    (suffix_count caller noQuantum m ell width base modulus remaining position bounded path))

/-- The strong native paid Stage pool still includes H, MZ and selected reset. -/
def oddBasePool (width : Nat) : ResourcePool model :=
  Measured.Resources.oneQubit +
    (Clean.oddPool (oracles := .empty) (services := .empty) width + Stage.tailPool 0)

/-- Strong pools charge all original chronological feedback opportunities. -/
def suffixOddPool (width remaining position : Nat) : ResourcePool model :=
  remaining • oddBasePool width +
    Measured.Resources.feedbackWork remaining position • Measured.Resources.oneQubit

/-- This pure pool recurrence does not inspect or replace an execution path. -/
lemma suffixOddPool_succ (width remaining position : Nat) :
    Measured.Resources.oneQubit +
      (Clean.oddPool (oracles := .empty) (services := .empty) width + Stage.tailPool position) +
      suffixOddPool width remaining (position + 1) =
    suffixOddPool width (remaining + 1) position := by
  simp only [suffixOddPool, oddBasePool, Stage.tailPool,
    Measured.Resources.measuredFeedbackWork_succ, succ_nsmul, add_nsmul,
    zero_nsmul, zero_add]
  ac_rfl

/-- Strong supported time retains each real serial swap and the triangular phase prefix. -/
def suffixOddTime (width remaining position : Nat) : Nat :=
  remaining * ((2 * width * MAC.oddRowTime width + 3 * width) + 3) +
    Measured.Resources.feedbackWork remaining position

/-- This independent arithmetic identity composes the same real Stage durations. -/
lemma suffixOddTime_succ (width remaining position : Nat) :
    (2 * width * MAC.oddRowTime width + 3 * width + position + 3) +
      suffixOddTime width remaining (position + 1) =
    suffixOddTime width (remaining + 1) position := by
  dsimp only [suffixOddTime]
  rw [Measured.Resources.measuredFeedbackWork_succ,
    Nat.succ_mul remaining ((2 * width * MAC.oddRowTime width + 3 * width) + 3)]
  omega

/-- A resource bundle records the same actual trace, duration and paid classical operations. -/
def OddBounds (width bits remaining position : Nat) (events : List (Resource.Event model))
    (time : Nat) : Prop :=
  ResourcePool.ofList (Reduction.quantumEvents events) ≤ suffixOddPool width remaining position ∧
    time ≤ suffixOddTime width remaining position ∧
    Reduction.classicalOperations events ≤
      sumBound (stageClassicalBound width bits) remaining position

private lemma resource_product_zero {R : Register} (left right : HilbertOperator R)
    (zero : left = 0 ∨ right = 0) : left * right = 0 := by
  rcases zero with zero | zero <;> simp only [zero, zero_mul, mul_zero]

/-- Independent ledger algebra combines the same native odd Stage records. -/
private lemma odd_composition {R : Register} (width bits remaining : Nat) (large : 5 ≤ width)
    (position : Fin bits) (head tail : HilbertOperator R)
    (headEvents tailEvents : List (Resource.Event model)) (headTime tailTime : Nat)
    (first : head = 0 ∨ Stage.OddBounds width position.rev.val position.val headEvents headTime)
    (last : tail = 0 ∨ OddBounds width bits remaining (position.val + 1) tailEvents tailTime) :
    tail * head = 0 ∨ OddBounds width bits (remaining + 1) position.val
      (headEvents ++ tailEvents) (headTime + tailTime) := by
  have wide : width ≠ 0 := by omega
  rcases first with zero | first
  · exact Or.inl (resource_product_zero _ _ (Or.inr zero))
  rcases last with zero | last
  · exact Or.inl (resource_product_zero _ _ (Or.inl zero))
  right
  refine ⟨?_, ?_, ?_⟩
  · rw [Reduction.quantumEvents_append, ResourcePool.ofList_append]
    exact (add_le_add first.1 last.1).trans_eq (suffixOddPool_succ width remaining position.val)
  · exact (Nat.add_le_add first.2.1 last.2.1).trans_eq
      (suffixOddTime_succ width remaining position.val)
  · have paid := first.2.2.trans_eq
      (show _ = stageClassicalBound width bits position.val from by
        simp only [stageClassicalBound, Fin.val_rev, ite_eq_right wide]
        omega)
    rw [Reduction.classicalOperations_append]
    exact Nat.add_le_add paid last.2.2
/-- This read-only data value is the unchanged actual Stage on original caller refs. -/
private def resourceStageRecord (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (position : Fin (ell + m))
    (environment : model.Environment) :=
  Stage.actual caller noQuantum m ell width true (firstCell caller noQuantum m ell width)
    (input caller noQuantum m ell width base) (input caller noQuantum m ell width modulus)
    position environment
/-- Strong odd bounds follow each actual record; zero operators never supply a fake trace. -/
lemma suffix_odd_bounds (base : CInputRef caller (.unsignedWord width))
    (modulus : CInputRef caller (.unsignedWord (width + 1))) (environment : model.Environment)
    (large : 5 ≤ width) (remaining : Nat) :
    ∀ position (bounded : position + remaining ≤ ell + m)
      (store : Store (Ctx caller noQuantum m ell width)),
      0 < (store.read (input caller noQuantum m ell width modulus)).toNat →
      (store.read (input caller noQuantum m ell width modulus)).toNat < 2 ^ width →
      (BitVec.ofNat width
        (store.read (input caller noQuantum m ell width modulus)).toNat).getLsbD 0 = true →
    let chosen := suffixActual caller noQuantum m ell width base modulus environment
      remaining position bounded
    let : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (store, hidden) outcome = 0 ∨
      OddBounds width (ell + m) remaining position
        ((suffix caller noQuantum m ell width base modulus remaining position bounded).eventTrace
          (chosen.2.2.record (store, hidden) outcome).2)
        ((suffix caller noQuantum m ell width base modulus remaining position bounded).quantumTime
          (chosen.2.2.record (store, hidden) outcome).2) := by
  induction remaining with
  | zero =>
      intro position bounded store positive strict odd chosen finite hidden outcome
      right
      simp [OddBounds, suffix, suffixOn, suffixOf, suffixOddPool, suffixOddTime,
        Measured.Resources.feedbackWork, sumBound, Circuit.eventTrace, Reduction.quantumEvents,
        Reduction.classicalOperations]
  | succ remaining ih =>
      intro position bounded store positive strict odd chosen finite hidden outcome
      let current : Fin (ell + m) := ⟨position, by omega⟩
      let head := resourceStageRecord caller noQuantum m ell width base modulus current environment
      let tail := suffixActual caller noQuantum m ell width base modulus environment
        remaining (position + 1) (by omega)
      let : Fintype head.1 := head.2.1
      let : Fintype tail.1 := tail.2.1
      have first := Stage.actual_odd_bounds caller noQuantum m ell width true
        (firstCell caller noQuantum m ell width) (input caller noQuantum m ell width base)
        (input caller noQuantum m ell width modulus) current environment large store positive
        strict odd hidden outcome.1
      have nextRead := congrArg CShape.Value.toNat
        (stage_read caller noQuantum m ell width base modulus current environment modulus
          (store, hidden) outcome.1)
      have nextPositive := lt_of_lt_of_eq positive nextRead.symm
      have nextStrict := nextRead.trans_lt strict
      have nextOdd := (congrArg
        (fun value : Nat => (BitVec.ofNat width value).getLsbD 0) nextRead).trans odd
      have last := ih (position + 1) (by omega)
        (head.2.2.record (store, hidden) outcome.1).1.1 nextPositive nextStrict nextOdd
        (head.2.2.record (store, hidden) outcome.1).1.2 outcome.2
      have merged := odd_composition (R := (Ctx caller noQuantum m ell width).register)
        width (ell + m) remaining large current
        (head.2.2.operator (store, hidden) outcome.1)
        (tail.2.2.operator (head.2.2.record (store, hidden) outcome.1).1 outcome.2)
        _ _ _ _ first last
      exact merged

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
