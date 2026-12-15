/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Weight

/-!
# Complex arithmetic amplitudes along the actual recorded outcomes

The same real stage outcomes used by the arithmetic weights now retain
their complex amplitudes. Both recursions use the actual Store and hidden
state returned by each stage.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured

private def suffixAmplitudeOf {ctx : RuntimeCtx .quantum} {bits : Nat}
    (code : Fin bits → Circuit model ctx ctx) (environment : model.Environment)
    (instrument : ∀ index, RecordedInstrument.Packed (code index) environment)
    (scalar : ∀ index, (Store ctx × model.HiddenState) → (instrument index).1 → ℂ) :
    (remaining position : Nat) → (bounded : position + remaining ≤ bits) →
      (Store ctx × model.HiddenState) →
      (Stream.suffixActualOf code environment instrument remaining position bounded).1 → ℂ
  | 0, _, _, _, _ => 1
  | remaining + 1, position, _, before, outcome =>
      let current : Fin bits := ⟨position, by omega⟩
      let stage := instrument current
      let : Fintype stage.1 := stage.2.1
      scalar current before outcome.1 *
        suffixAmplitudeOf code environment instrument scalar remaining (position + 1) (by omega)
          (stage.2.2.record before outcome.1).1 outcome.2

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

section First

variable (generator : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)

/-- The actual arithmetic amplitude of the first suffix. -/
def firstSuffixAmplitude :
    (remaining position : Nat) → (bounded : position + remaining ≤ ell + m) →
      (Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState) →
      (Stream.suffixActual caller noQuantum m ell (width + 1) generator modulus environment
        remaining position bounded).1 → ℂ :=
  suffixAmplitudeOf (firstStage caller noQuantum m ell (width + 1) generator modulus)
    environment (firstActualStage caller noQuantum m ell (width + 1) generator modulus environment)
    (fun index => firstStageScalar caller noQuantum m ell width generator modulus index environment)

/-- Its squared modulus is the previously normalized first suffix weight. -/
lemma first_suffix_weight_norm (remaining : Nat) :
    ∀ (position : Nat) (bounded : position + remaining ≤ ell + m)
      (before : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState)
      (outcome : (Stream.suffixActual caller noQuantum m ell (width + 1) generator modulus
        environment remaining position bounded).1),
      firstSuffixWeight caller noQuantum m ell width generator modulus environment
        remaining position bounded before outcome =
      ‖firstSuffixAmplitude caller noQuantum m ell width generator modulus environment
        remaining position bounded before outcome‖ ^ 2 := by
  induction remaining with
  | zero =>
      intros
      change (1 : ℝ) = ‖(1 : ℂ)‖ ^ 2
      rw [norm_one, one_pow]
  | succ remaining induction =>
      intro position bounded before outcome
      let current : Fin (ell + m) := ⟨position, by omega⟩
      let stage := firstRecorded caller noQuantum m ell width generator modulus current environment
      let : Fintype stage.1 := stage.2.1
      let next := (stage.2.2.record before outcome.1).1
      let scalar := firstStageScalar caller noQuantum m ell width generator modulus current
        environment before outcome.1
      change ‖scalar‖ ^ 2 * firstSuffixWeight caller noQuantum m ell width generator modulus
        environment remaining (position + 1) (by omega) next outcome.2 =
          ‖scalar * firstSuffixAmplitude caller noQuantum m ell width generator modulus
            environment remaining (position + 1) (by omega) next outcome.2‖ ^ 2
      rw [induction (position + 1) (by omega) next outcome.2, norm_mul, mul_pow]

end First

section Second

variable (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)

/-- The actual arithmetic amplitude of the second suffix within the paid inverse scope. -/
def secondSuffixAmplitude :
    (remaining position : Nat) → (bounded : position + remaining ≤ ell) →
      (Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState) →
      (secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
        remaining position bounded).1 → ℂ :=
  suffixAmplitudeOf (secondStage caller noQuantum m ell (width + 1) modulus) environment
    (fun index => secondStageActual caller noQuantum m ell (width + 1) modulus index environment)
    (fun index => secondStageScalar caller noQuantum m ell width modulus index environment)

/-- Its squared modulus is the previously normalized scoped second suffix weight. -/
lemma second_suffix_weight_norm (remaining : Nat) :
    ∀ (position : Nat) (bounded : position + remaining ≤ ell)
      (before : Store (ScopedCtx caller noQuantum m ell (width + 1)) × model.HiddenState)
      (outcome : (secondSuffixActual caller noQuantum m ell (width + 1) modulus environment
        remaining position bounded).1),
      secondSuffixWeight caller noQuantum m ell width modulus environment
        remaining position bounded before outcome =
      ‖secondSuffixAmplitude caller noQuantum m ell width modulus environment
        remaining position bounded before outcome‖ ^ 2 := by
  induction remaining with
  | zero =>
      intros
      change (1 : ℝ) = ‖(1 : ℂ)‖ ^ 2
      rw [norm_one, one_pow]
  | succ remaining induction =>
      intro position bounded before outcome
      let current : Fin ell := ⟨position, by omega⟩
      let stage := secondRecorded caller noQuantum m ell width modulus current environment
      let : Fintype stage.1 := stage.2.1
      let next := (stage.2.2.record before outcome.1).1
      let scalar := secondStageScalar caller noQuantum m ell width modulus current environment
        before outcome.1
      change ‖scalar‖ ^ 2 * secondSuffixWeight caller noQuantum m ell width modulus environment
        remaining (position + 1) (by omega) next outcome.2 =
          ‖scalar * secondSuffixAmplitude caller noQuantum m ell width modulus environment
            remaining (position + 1) (by omega) next outcome.2‖ ^ 2
      rw [induction (position + 1) (by omega) next outcome.2, norm_mul, mul_pow]

end Second

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  (before : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState)

/-- The exact complex arithmetic factor of a complete member outcome. -/
def jointAmplitude
    (outcome : (actual caller noQuantum m ell (width + 1) generator target modulus
      environment).1) : ℂ :=
  firstSuffixAmplitude caller noQuantum m ell width generator modulus environment
      (ell + m) 0 (by omega) before outcome.1 *
    secondSuffixAmplitude caller noQuantum m ell width modulus environment ell 0 (by simp)
      (secondInput caller noQuantum m ell width generator target modulus environment before
        outcome.1) outcome.2.2

/-- The complete fixed-tag normalization uses the squared modulus of this very amplitude. -/
lemma joint_weight_norm
    (outcome : (actual caller noQuantum m ell (width + 1) generator target modulus
      environment).1) :
    jointWeight caller noQuantum m ell width generator target modulus environment before outcome =
      ‖jointAmplitude caller noQuantum m ell width generator target modulus environment before
        outcome‖ ^ 2 := by
  let afterFirst := secondInput caller noQuantum m ell width generator target modulus
    environment before outcome.1
  have first := first_suffix_weight_norm caller noQuantum m ell width generator modulus
    environment (ell + m) 0 (by omega) before outcome.1
  have second := second_suffix_weight_norm caller noQuantum m ell width modulus environment
    ell 0 (by simp) afterFirst outcome.2.2
  unfold jointWeight jointAmplitude
  refine (congrArg₂ (fun left right : ℝ => left * right) first second).trans ?_
  rw [norm_mul, mul_pow]

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
