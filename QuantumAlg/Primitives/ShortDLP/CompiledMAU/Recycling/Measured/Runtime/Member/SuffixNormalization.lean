/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.MeasurementFiber
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Arithmetic
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Arithmetic

/-!
# Fixed-readout arithmetic normalization for the actual suffixes

Every recursive weight uses the Store and hidden state returned by the
current actual recorded outcome. The remaining arithmetic weight is one
pointwise for that precise return and the fixed chronological measured tail.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open MAU.Multiplication.Gidney.Measured.Runtime
open ShortDLP.CompiledMAU.Recycling.Measured
open QuantumFourierTransform.Semiclassical (Bits)
open scoped BigOperators

attribute [local instance] Classical.decEq

private lemma sum_tagged_pair_weight {First Second FirstTags SecondTags : Type}
    [Fintype First] [Fintype Second] [DecidableEq FirstTags] [DecidableEq SecondTags]
    [DecidableEq (FirstTags × SecondTags)]
    (headTag : First → FirstTags) (tailTag : Second → SecondTags)
    (headWeight : First → ℝ) (tailWeight : First → Second → ℝ)
    (headMeasured : FirstTags) (tailMeasured : SecondTags)
    (tailNormalized : ∀ head : First, (∑ tail : Second,
      if tailTag tail = tailMeasured then tailWeight head tail else 0) = 1) :
    (∑ outcome : First × Second,
      if (headTag outcome.1, tailTag outcome.2) = (headMeasured, tailMeasured) then
        headWeight outcome.1 * tailWeight outcome.1 outcome.2 else 0) =
      ∑ head : First, if headTag head = headMeasured then headWeight head else 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro head _
  calc
    _ = ∑ tail : Second, (if headTag head = headMeasured then headWeight head else 0) *
        (if tailTag tail = tailMeasured then tailWeight head tail else 0) := by
      apply Finset.sum_congr rfl
      intro tail _
      by_cases sameHead : headTag head = headMeasured <;>
        by_cases sameTail : tailTag tail = tailMeasured <;>
          simp [Prod.mk.injEq, sameHead, sameTail]
    _ = _ := by rw [← Finset.mul_sum, tailNormalized head, mul_one]

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

section First

variable
  (generator : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (environment : model.Environment)

/-- Product of the actual arithmetic weights along the full first suffix record. -/
def firstSuffixWeight :
    (remaining position : Nat) → (bounded : position + remaining ≤ ell + m) →
      (Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState) →
      (Stream.suffixActual caller noQuantum m ell (width + 1) generator modulus environment
        remaining position bounded).1 → ℝ
  | 0, _, _, _, _ => 1
  | remaining + 1, position, _, before, outcome =>
      let current : Fin (ell + m) := ⟨position, by omega⟩
      let stage := firstRecorded caller noQuantum m ell width generator modulus
        current environment
      letI : Fintype stage.1 := stage.2.1
      ‖firstStageScalar caller noQuantum m ell width generator modulus current environment
        before outcome.1‖ ^ 2 *
          firstSuffixWeight remaining (position + 1) (by omega)
            (stage.2.2.record before outcome.1).1 outcome.2

/-- For each fixed measured tuple, all actual first-suffix arithmetic labels have weight one. -/
lemma first_suffix_fiber_weight (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ) :
    ∀ (remaining position : Nat) (bounded : position + remaining ≤ ell + m)
      (before : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState),
      (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N →
      (before.1.read (firstBase caller noQuantum m ell width generator)).toNat =
        (unit : ZMod N).val →
      ∀ (measured : Bits remaining),
        let actual := Stream.suffixActual caller noQuantum m ell (width + 1)
          generator modulus environment remaining position bounded
        letI : Fintype actual.1 := actual.2.1
        (∑ outcome : actual.1,
          if firstTags caller noQuantum m ell (width + 1) generator modulus environment
            remaining position bounded outcome = measured then
              firstSuffixWeight caller noQuantum m ell width generator modulus environment
                remaining position bounded before outcome
          else 0) = 1 := by
  intro remaining
  induction remaining with
  | zero =>
      intro position bounded before modulusValue baseValue measured
      cases measured
      change (∑ _outcome : Unit, if () = () then (1 : ℝ) else 0) = 1
      rw [Fintype.sum_unique]
      split_ifs with impossible
      · rfl
      · exact (impossible rfl).elim
  | succ remaining induction =>
      intro position bounded before modulusValue baseValue measured
      rcases measured with ⟨measuredHead, measuredTail⟩
      let current : Fin (ell + m) := ⟨position, by omega⟩
      let stage := firstRecorded caller noQuantum m ell width generator modulus
        current environment
      let suffix := Stream.suffixActual caller noQuantum m ell (width + 1)
        generator modulus environment remaining (position + 1) (by omega)
      let : Fintype stage.1 := stage.2.1
      let : Fintype suffix.1 := suffix.2.1
      let tag := firstTag caller noQuantum m ell (width + 1) generator modulus environment current
      let tailTags := firstTags caller noQuantum m ell (width + 1) generator modulus environment
        remaining (position + 1) (by omega)
      let middle (outcome : stage.1) := (stage.2.2.record before outcome).1
      let headWeight (outcome : stage.1) :=
        ‖firstStageScalar caller noQuantum m ell width generator modulus current environment
          before outcome‖ ^ 2
      let tailWeight (head : stage.1) (tail : suffix.1) :=
        firstSuffixWeight caller noQuantum m ell width generator modulus environment
          remaining (position + 1) (by omega) (middle head) tail
      change (∑ outcome : stage.1 × suffix.1,
        if (tag outcome.1, tailTags outcome.2) = (measuredHead, measuredTail) then
          headWeight outcome.1 * tailWeight outcome.1 outcome.2 else 0) = 1
      calc
        _ = ∑ head : stage.1, if tag head = measuredHead then headWeight head else 0 := by
          refine sum_tagged_pair_weight tag tailTags headWeight tailWeight measuredHead
            measuredTail ?_
          intro head
          have modulusSame := Stream.stage_read caller noQuantum m ell (width + 1) generator
            modulus current environment modulus before head
          have baseSame := Stream.stage_read caller noQuantum m ell (width + 1) generator
            modulus current environment generator before head
          have nextModulus := (congrArg (fun value : CShape.Value (.unsignedWord (width + 2)) =>
            value.toNat) modulusSame).trans modulusValue
          have nextBase := (congrArg (fun value : CShape.Value (.unsignedWord (width + 1)) =>
            value.toNat) baseSame).trans baseValue
          exact induction (position + 1) (by omega) (middle head) nextModulus nextBase measuredTail
        _ = 1 :=
          first_stage_fiber_weight caller noQuantum m ell width generator modulus current
            environment before (lt_of_lt_of_eq positive modulusValue.symm)
            (modulusValue.trans_le fitted) (Prepared.unitAtRead modulusValue unit)
            (baseValue.trans (Prepared.unitAtRead_value modulusValue unit).symm) measuredHead

end First

section Second

variable (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (environment : model.Environment)

/-- Product of the actual arithmetic weights in the scoped second suffix. -/
def secondSuffixWeight :
    (remaining position : Nat) → (bounded : position + remaining ≤ ell) →
      (Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState) →
      (secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
        remaining position bounded).1 → ℝ
  | 0, _, _, _, _ => 1
  | remaining + 1, position, _, before, outcome =>
      let current : Fin ell := ⟨position, by omega⟩
      let stage := secondRecorded caller noQuantum m ell width modulus current environment
      letI : Fintype stage.1 := stage.2.1
      ‖secondStageScalar caller noQuantum m ell width modulus current environment
        before outcome.1‖ ^ 2 *
          secondSuffixWeight remaining (position + 1) (by omega)
            (stage.2.2.record before outcome.1).1 outcome.2

/-- For each fixed measured tuple, the scoped second-suffix arithmetic weight is one. -/
lemma second_suffix_fiber_weight (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ) :
    ∀ (remaining position : Nat) (bounded : position + remaining ≤ ell)
      (before : Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState),
      (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat = N →
      (before.1.read (secondBase caller noQuantum m ell width)).toNat = (unit : ZMod N).val →
      ∀ (measured : Bits remaining),
        let actual := secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
          remaining position bounded
        letI : Fintype actual.1 := actual.2.1
        (∑ outcome : actual.1,
          if secondTags caller noQuantum m ell (width + 1) modulus environment
            remaining position bounded outcome = measured then
              secondSuffixWeight caller noQuantum m ell width modulus environment
                remaining position bounded before outcome
          else 0) = 1 := by
  intro remaining
  induction remaining with
  | zero =>
      intro position bounded before modulusValue baseValue measured
      cases measured
      change (∑ _outcome : Unit, if () = () then (1 : ℝ) else 0) = 1
      rw [Fintype.sum_unique]
      split_ifs with impossible
      · rfl
      · exact (impossible rfl).elim
  | succ remaining induction =>
      intro position bounded before modulusValue baseValue measured
      rcases measured with ⟨measuredHead, measuredTail⟩
      let current : Fin ell := ⟨position, by omega⟩
      let stage := secondRecorded caller noQuantum m ell width modulus current environment
      let suffix := secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
        remaining (position + 1) (by omega)
      let : Fintype stage.1 := stage.2.1
      let : Fintype suffix.1 := suffix.2.1
      let tag := secondTag caller noQuantum m ell (width + 1) modulus environment current
      let tailTags := secondTags caller noQuantum m ell (width + 1) modulus environment
        remaining (position + 1) (by omega)
      let middle (outcome : stage.1) := (stage.2.2.record before outcome).1
      let headWeight (outcome : stage.1) :=
        ‖secondStageScalar caller noQuantum m ell width modulus current environment
          before outcome‖ ^ 2
      let tailWeight (head : stage.1) (tail : suffix.1) :=
        secondSuffixWeight caller noQuantum m ell width modulus environment
          remaining (position + 1) (by omega) (middle head) tail
      change (∑ outcome : stage.1 × suffix.1,
        if (tag outcome.1, tailTags outcome.2) = (measuredHead, measuredTail) then
          headWeight outcome.1 * tailWeight outcome.1 outcome.2 else 0) = 1
      calc
        _ = ∑ head : stage.1, if tag head = measuredHead then headWeight head else 0 := by
          refine sum_tagged_pair_weight tag tailTags headWeight tailWeight measuredHead
            measuredTail ?_
          intro head
          have retained := second_stage_reads caller noQuantum m ell width modulus current
            environment before head
          have nextModulus := (congrArg CShape.Value.toNat retained.2).trans modulusValue
          have nextBase := (congrArg CShape.Value.toNat retained.1).trans baseValue
          exact induction (position + 1) (by omega) (middle head) nextModulus nextBase measuredTail
        _ = 1 :=
          second_stage_fiber_weight caller noQuantum m ell width modulus current
            environment before (lt_of_lt_of_eq positive modulusValue.symm)
            (modulusValue.trans_le fitted) (Prepared.unitAtRead modulusValue unit)
            (baseValue.trans (Prepared.unitAtRead_value modulusValue unit).symm) measuredHead

end Second

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
