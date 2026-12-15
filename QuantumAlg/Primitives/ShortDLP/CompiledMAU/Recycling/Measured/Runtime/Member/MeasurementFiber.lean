/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.ChronologicalReadout
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.PowerNormalization
import Mathlib.Tactic.Ring

/-!
# Common arithmetic scalars in the actual measured stage fibers

The recorded Power supplies the arithmetic label and its scalar. The
physical H, feedback and measurement supply the canonical word action for
the observed bit. Keeping that bit fixed leaves normalized weight over the
real arithmetic labels [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open MAU.Exponentiation.Gidney.Measured.Runtime
open scoped BigOperators

attribute [local instance] Classical.decEq

section Power

variable (ctx : RuntimeCtx .quantum) (width : Nat)
  (wires : (Physical.qubits (width + 1)).toQuantum.wires = ctx.quantumLayout.wires)
  (base : CInputRef ctx (.unsignedWord (width + 1)))
  (modulus : CInputRef ctx (.unsignedWord (width + 2)))
  (index : Nat) (environment : model.Environment)
  (before : Store ctx × model.HiddenState)

private abbrev stagePower :=
  Power.positiveActual (oracles := .empty) (services := .empty)
    (ctx := ctx) (Data := Physical.Registers (width + 1))
    (encoding := Physical.encoding (width + 1)) (width := width)
    (Physical.layout (width + 1)) (Physical.qubits (width + 1)) wires base modulus index environment

/-- Only the actual Power label determines whether its common scalar contributes. -/
private def powerLabelScalar
    (outcome : (stagePower ctx width wires base modulus index environment).1) : Complex :=
  let power := stagePower ctx width wires base modulus index environment
  letI : Fintype power.1 := power.2.1
  if power.2.2.operator before outcome = 0 then 0
  else EncodedPower.powerScalar ctx width base modulus index environment before

private lemma power_label_ket
    (positive : 0 < (before.1.read modulus).toNat)
    (fitted : (before.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (before.1.read modulus).toNat)ˣ)
    (baseValue : (before.1.read base).toNat = (unit : ZMod (before.1.read modulus).toNat).val)
    (outcome : (stagePower ctx width wires base modulus index environment).1) :
    let power := stagePower ctx width wires base modulus index environment
    letI : Fintype power.1 := power.2.1
    ∀ (Reference : Register) (bit : Fin 2) (input : Fin (2 ^ (width + 1)))
      (reference : Reference.Index), input.val < (before.1.read modulus).toNat →
      (referenceLift Reference (power.2.2.operator before outcome)).applyVec
          (EncodedPower.wordKet ctx (width + 1) wires Reference bit input reference) =
        powerLabelScalar ctx width wires base modulus index environment before outcome •
          EncodedPower.imageKet ctx (width + 1) wires Reference (before.1.read modulus).toNat
            positive fitted unit index bit input reference := by
  dsimp only
  intro Reference bit input reference canonical
  let power := stagePower ctx width wires base modulus index environment
  let : Fintype power.1 := power.2.1
  by_cases zero : power.2.2.operator before outcome = 0
  · have scalarZero : powerLabelScalar ctx width wires base modulus index environment before
        outcome = 0 := ite_eq_left zero
    rw [scalarZero, zero, zero_smul]
    ext coordinate
    simp [HilbertOperator.applyVec_apply, referenceLift]
  · have action := EncodedPower.power_word_ket ctx width wires base modulus index environment
      before positive fitted unit baseValue outcome
    rcases action with absent | acted
    · exact (zero absent).elim
    · have coefficient : powerLabelScalar ctx width wires base modulus index environment before
          outcome = EncodedPower.powerScalar ctx width base modulus index environment before :=
        ite_eq_right zero
      rw [coefficient]
      exact acted Reference bit input reference canonical

private lemma power_label_weight_sum
    (positive : 0 < (before.1.read modulus).toNat)
    (fitted : (before.1.read modulus).toNat ≤ 2 ^ (width + 1))
    (unit : (ZMod (before.1.read modulus).toNat)ˣ)
    (baseValue : (before.1.read base).toNat = (unit : ZMod (before.1.read modulus).toNat).val) :
    let power := stagePower ctx width wires base modulus index environment
    letI : Fintype power.1 := power.2.1
    (∑ outcome : power.1,
      ‖powerLabelScalar ctx width wires base modulus index environment before outcome‖ ^ 2) = 1 :=
  by
    simpa only [powerLabelScalar, apply_ite norm, ite_pow, norm_zero,
      zero_pow (by decide : 2 ≠ 0)] using
      power_scalar_weight_sum ctx width wires base modulus index environment before positive
        fitted unit baseValue

end Power

private lemma measured_fiber_sum {Label : Type} [Fintype Label] {dimension : Nat}
    (tag : Fin dimension ≃ Fin 2) (weight : Label → ℝ) (measured : Fin 2) :
    (∑ outcome : Unit × (Label × Fin dimension),
      if tag outcome.2.2 = measured then weight outcome.2.1 else 0) =
      ∑ arithmetic : Label, weight arithmetic := by
  rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro arithmetic _
  simp [← Equiv.eq_symm_apply]

private lemma stage_image_scalar {ctx : RuntimeCtx .quantum} {width : Nat}
    (wires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (Reference : Register) (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (index : Nat) (input : Fin (2 ^ width))
    (reference : Reference.Index) (scalar feedback : Complex) (measured : Fin 2) :
    Stage.stageImageVector ctx width wires Reference N positive fitted unit index 0 input
        reference scalar feedback measured =
      scalar • Stage.stageImageVector ctx width wires Reference N positive fitted unit index 0
        input reference 1 feedback measured := by
  simp only [Stage.stageImageVector, Finset.smul_sum, smul_smul, mul_one]
  apply Finset.sum_congr rfl
  intro bit _
  exact congrArg (fun coefficient : ℂ => coefficient • _) (by ring)

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev PhysicalCtx := Ctx caller noQuantum m ell (width + 1)

private abbrev InverseCtx := ScopedCtx caller noQuantum m ell (width + 1)

private abbrev outerWires := context_wires caller noQuantum m ell (width + 1)

private abbrev inverseWires :=
  Stage.placed_wires caller noQuantum m ell (width + 1) (Inputs.extension (width := width + 1))

section First

variable (generator : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (position : Fin (ell + m))
  (environment : model.Environment) (before : Store (PhysicalCtx caller noQuantum m ell width) ×
    model.HiddenState)

private abbrev firstBase := Stream.input caller noQuantum m ell (width + 1) generator

private abbrev firstModulus := Stream.input caller noQuantum m ell (width + 1) modulus

private abbrev firstRecorded :=
  firstActualStage caller noQuantum m ell (width + 1) generator modulus environment position

/-- The scalar of the actual first-stage Power label, before the actual measured tag. -/
def firstStageScalar
    (outcome : (firstRecorded caller noQuantum m ell width generator modulus
      position environment).1) : Complex :=
  powerLabelScalar (PhysicalCtx caller noQuantum m ell width) width
    (outerWires caller noQuantum m ell width) (firstBase caller noQuantum m ell width generator)
    (firstModulus caller noQuantum m ell width modulus) position.rev.val environment before
    outcome.2.1

/-- Each canonical word column of the first physical matrix has one arithmetic scalar. -/
lemma first_stage_scalar_action
    (positive : 0 < (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat)
    (fitted : (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat ≤
      2 ^ (width + 1))
    (unit : (ZMod (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat)ˣ)
    (baseValue : (before.1.read (firstBase caller noQuantum m ell width generator)).toNat =
      (unit : ZMod (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat).val) :
    let stage := firstRecorded caller noQuantum m ell width generator modulus position environment
    letI : Fintype stage.1 := stage.2.1
    let ctx := PhysicalCtx caller noQuantum m ell width
    let W := outerWires caller noQuantum m ell width
    let N := (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat
    let feedback := feedbackScalar caller noQuantum m ell (width + 1) true
      (firstCell caller noQuantum m ell (width + 1)) position position.val le_rfl before.1
    ∀ outcome (Reference : Register) (input : Fin (2 ^ (width + 1)))
      (reference : Reference.Index), input.val < N →
      (referenceLift Reference (stage.2.2.operator before outcome)).applyVec
          (EncodedPower.wordKet ctx (width + 1) W Reference 0 input reference) =
        firstStageScalar caller noQuantum m ell width generator modulus position environment
          before outcome • Stage.stageImageVector ctx (width + 1) W Reference N positive fitted
            unit position.rev.val 0 input reference 1 feedback
            (firstTag caller noQuantum m ell (width + 1) generator modulus environment
              position outcome) := by
  dsimp only
  intro outcome Reference input reference canonical
  let ctx := PhysicalCtx caller noQuantum m ell width
  let wires := outerWires caller noQuantum m ell width
  let base := firstBase caller noQuantum m ell width generator
  let modRef := firstModulus caller noQuantum m ell width modulus
  let outputs := firstCell caller noQuantum m ell (width + 1)
  let scalar := firstStageScalar caller noQuantum m ell width generator modulus position
    environment before outcome
  have factor := Stage.positive_operator caller noQuantum m ell width true outputs base modRef
    position environment before outcome
  have power := power_label_ket ctx width wires base modRef position.rev.val environment before
    positive fitted unit baseValue outcome.2.1
  have chained := Stage.physical_word_image caller noQuantum m ell (width + 1) true
    outputs position environment before.1 outcome.2.2 _ positive fitted unit position.rev.val
    scalar power Reference 0 input reference canonical
  exact (Stage.reference_apply_congr factor Reference _).trans
    (chained.trans (stage_image_scalar wires Reference _ positive fitted unit position.rev.val input
      reference scalar _ _))

/-- Every fixed actual first-stage measured bit has arithmetic scalar weight exactly one. -/
lemma first_stage_fiber_weight
    (positive : 0 < (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat)
    (fitted : (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat ≤
      2 ^ (width + 1))
    (unit : (ZMod (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat)ˣ)
    (baseValue : (before.1.read (firstBase caller noQuantum m ell width generator)).toNat =
      (unit : ZMod (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat).val)
    (measured : Fin 2) :
    let stage := firstRecorded caller noQuantum m ell width generator modulus position environment
    letI : Fintype stage.1 := stage.2.1
    (∑ outcome : stage.1, if firstTag caller noQuantum m ell (width + 1) generator modulus
      environment position outcome = measured then
        ‖firstStageScalar caller noQuantum m ell width generator modulus position environment
          before outcome‖ ^ 2 else 0) = 1 := by
  let ctx := PhysicalCtx caller noQuantum m ell width
  let wires := outerWires caller noQuantum m ell width
  let base := firstBase caller noQuantum m ell width generator
  let modRef := firstModulus caller noQuantum m ell width modulus
  let power := stagePower ctx width wires base modRef position.rev.val environment
  let : Fintype power.1 := power.2.1
  let tag := exponentReadoutEquiv caller noQuantum m ell (width + 1)
  change (∑ outcome : Unit × (power.1 × _), if tag outcome.2.2 = measured then
    ‖powerLabelScalar ctx width wires base modRef position.rev.val environment before
      outcome.2.1‖ ^ 2 else 0) = 1
  exact (measured_fiber_sum tag _ measured).trans
    (power_label_weight_sum ctx width wires base modRef position.rev.val environment before
      positive fitted unit baseValue)

end First

section Second

variable (modulus : CInputRef caller (.unsignedWord (width + 2))) (position : Fin ell)
  (environment : model.Environment)
  (before : Store (InverseCtx caller noQuantum m ell width) × model.HiddenState)

private abbrev secondBase := inverseRead caller noQuantum m ell (width + 1)

private abbrev secondModulus := Inputs.input (width := width + 1)
  (Stream.input caller noQuantum m ell (width + 1) modulus)

private abbrev secondRecorded :=
  secondStageActual caller noQuantum m ell (width + 1) modulus position environment

/-- The scalar of the actual scoped Power label on the live paid inverse. -/
def secondStageScalar
    (outcome : (secondRecorded caller noQuantum m ell width modulus position environment).1) :
    Complex :=
  powerLabelScalar (InverseCtx caller noQuantum m ell width) width
    (inverseWires caller noQuantum m ell width) (secondBase caller noQuantum m ell width)
    (secondModulus caller noQuantum m ell width modulus) position.rev.val environment before
    outcome.2.1

/-- Each canonical word column of the second physical matrix has one arithmetic scalar. -/
lemma second_stage_scalar_action
    (positive : 0 < (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat)
    (fitted : (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat ≤
      2 ^ (width + 1))
    (unit : (ZMod (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat)ˣ)
    (baseValue :
      (before.1.read (secondBase caller noQuantum m ell width)).toNat =
        (unit : ZMod (before.1.read
          (secondModulus caller noQuantum m ell width modulus)).toNat).val) :
    let stage := secondRecorded caller noQuantum m ell width modulus position environment
    letI : Fintype stage.1 := stage.2.1
    let ctx := PhysicalCtx caller noQuantum m ell width
    let W := outerWires caller noQuantum m ell width
    let N := (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat
    let feedback := feedbackScalar caller noQuantum m ell (width + 1) true
      (secondCell caller noQuantum m ell (width + 1)) position position.val le_rfl
      (scopedProjection caller noQuantum m ell (width + 1) before.1)
    ∀ outcome (Reference : Register) (input : Fin (2 ^ (width + 1)))
      (reference : Reference.Index), input.val < N →
      (referenceLift Reference (stage.2.2.operator before outcome)).applyVec
          (EncodedPower.wordKet ctx (width + 1) W Reference 0 input reference) =
        secondStageScalar caller noQuantum m ell width modulus position environment
          before outcome • Stage.stageImageVector ctx (width + 1) W Reference N positive fitted
            unit position.rev.val 0 input reference 1 feedback
            (secondTag caller noQuantum m ell (width + 1) modulus environment
              position outcome) := by
  dsimp only
  intro outcome Reference input reference canonical
  let inner := InverseCtx caller noQuantum m ell width
  let wires := inverseWires caller noQuantum m ell width
  let base := secondBase caller noQuantum m ell width
  let modRef := secondModulus caller noQuantum m ell width modulus
  let outputs := secondCell caller noQuantum m ell (width + 1)
  let scalar := secondStageScalar caller noQuantum m ell width modulus position environment
    before outcome
  have factor := Stage.positive_operator_in caller noQuantum m ell width true outputs base modRef
    position environment before outcome
  have power := power_label_ket inner width wires base modRef position.rev.val environment before
    positive fitted unit baseValue outcome.2.1
  have chained := Stage.physical_word_image caller noQuantum m ell (width + 1) true
    outputs position environment (scopedProjection caller noQuantum m ell (width + 1) before.1)
    outcome.2.2 _ positive fitted unit position.rev.val scalar power Reference 0 input
    reference canonical
  exact (Stage.reference_apply_congr factor Reference _).trans
    (chained.trans (stage_image_scalar (outerWires caller noQuantum m ell width) Reference _
      positive fitted unit position.rev.val input reference scalar _ _))

/-- Every fixed actual second-stage measured bit has arithmetic scalar weight exactly one. -/
lemma second_stage_fiber_weight
    (positive : 0 < (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat)
    (fitted : (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat ≤
      2 ^ (width + 1))
    (unit : (ZMod (before.1.read (secondModulus caller noQuantum m ell width modulus)).toNat)ˣ)
    (baseValue : (before.1.read (secondBase caller noQuantum m ell width)).toNat =
      (unit : ZMod (before.1.read
        (secondModulus caller noQuantum m ell width modulus)).toNat).val)
    (measured : Fin 2) :
    let stage := secondRecorded caller noQuantum m ell width modulus position environment
    letI : Fintype stage.1 := stage.2.1
    (∑ outcome : stage.1, if secondTag caller noQuantum m ell (width + 1) modulus environment
      position outcome = measured then
        ‖secondStageScalar caller noQuantum m ell width modulus position environment before
          outcome‖ ^ 2 else 0) = 1 := by
  let inner := InverseCtx caller noQuantum m ell width
  let wires := inverseWires caller noQuantum m ell width
  let base := secondBase caller noQuantum m ell width
  let modRef := secondModulus caller noQuantum m ell width modulus
  let power := stagePower inner width wires base modRef position.rev.val environment
  let : Fintype power.1 := power.2.1
  let tag := exponentReadoutEquiv caller noQuantum m ell (width + 1)
  change (∑ outcome : Unit × (power.1 × _), if tag outcome.2.2 = measured then
    ‖powerLabelScalar inner width wires base modRef position.rev.val environment before
      outcome.2.1‖ ^ 2 else 0) = 1
  exact (measured_fiber_sum tag _ measured).trans
    (power_label_weight_sum inner width wires base modRef position.rev.val environment before
      positive fitted unit baseValue)

end Second

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
