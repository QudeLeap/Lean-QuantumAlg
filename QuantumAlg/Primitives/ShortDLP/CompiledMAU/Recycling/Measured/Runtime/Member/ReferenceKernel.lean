/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Execution.Instrument.Remap
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Comparison
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Born
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Observed

/-!
# Store-weighted reference kernel of the executed measured member

The real member writes its two chronological tuples and preserves every
unrelated cell. Summing the actual recorded outcomes implements the original
Fourier weights beside the complete incoming reference density.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev PhysicalCtx := context caller noQuantum m ell (width + 1)

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  {wordWidth : Nat} (sourceModulus : BitVec wordWidth) [NeZero sourceModulus.toNat]

/-- Fold the original two-frequency law against an observer of the complete returned Store. -/
def memberStoreWeight (unit targetUnit : (ZMod sourceModulus.toNat)ˣ)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (store : Store (PhysicalCtx caller noQuantum m ell width)) : ℂ :=
  ∑ readout : MemberReadouts m ell,
    weight (memberReadoutStore caller noQuantum m ell (width + 1) store readout) *
      (memberFourierWeight m ell wordWidth sourceModulus unit targetUnit
        (measuredMemberFrequencies m ell readout).1 (measuredMemberFrequencies m ell readout).2 : ℂ)

private lemma sum_weighted_tags {Label Tag : Type} [Fintype Label] [Fintype Tag] [DecidableEq Tag]
    (tag : Label → Tag) (weight : Tag → ℂ) (coefficient : Label → ℂ) :
    (∑ outcome, weight (tag outcome) * coefficient outcome) =
      ∑ observed, weight observed *
        (∑ outcome, if tag outcome = observed then coefficient outcome else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_ite, mul_zero, Fintype.sum_ite_eq]

private lemma reference_sum_of_records {Original Outcome Returned : Type}
    [Fintype Original] [Fintype Outcome] [Fintype Returned] [DecidableEq Returned]
    {Local Reference : Register} (state : ExecutionState Returned (Local.prod Reference))
    (record : Original → Outcome → Returned)
    (part : Original → Outcome → HilbertOperator (Local.prod Reference))
    (blocks : ∀ result, (state.block result).matrix =
      ∑ original, ∑ outcome,
        if record original outcome = result then part original outcome else 0)
    (weight : Returned → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum state (fun entry _ => weight entry) left right =
      ∑ original, ∑ outcome, weight (record original outcome) *
        (∑ basis : Local.Index, part original outcome (basis, left) (basis, right)) := by
  unfold ExecutionState.referenceFiberSum
  simp_rw [blocks, Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply,
    Finset.mul_sum, mul_ite, mul_zero]
  calc
    _ = ∑ basis : Local.Index, ∑ original : Original, ∑ outcome : Outcome,
          weight (record original outcome) * part original outcome (basis, left) (basis, right) :=
      by
        apply Finset.sum_congr rfl
        intro basis _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro original _
        rw [Finset.sum_comm]
        simp only [Fintype.sum_ite_eq]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro original _
      rw [Finset.sum_comm]

private def memberTrace {Reference : Register}
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index)
    (matrix : HilbertOperator ((PhysicalCtx caller noQuantum m ell width).register.prod
      Reference)) : ℂ :=
  let ctx := PhysicalCtx caller noQuantum m ell width
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  letI : Fintype chosen.1 := chosen.2.1
  ∑ outcome : chosen.1,
    let op := referenceLift Reference (chosen.2.2.operator before outcome)
    weight (chosen.2.2.record before outcome).1.1 *
      (∑ basis : ctx.register.Index,
        (op * matrix * op.conjTranspose) (basis, left) (basis, right))

private lemma member_actual_reference_sum {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (PhysicalCtx caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index) :
    let code := program caller noQuantum m ell (width + 1) generator target modulus
    ExecutionState.referenceFiberSum (code.execute environment Reference state)
        (fun entry _ => weight entry.1) left right =
      ∑ original : Store (PhysicalCtx caller noQuantum m ell width) × (model.HiddenState × History),
        memberTrace caller noQuantum m ell width generator target modulus environment
          (original.1, original.2.1) weight left right (state.block original).matrix := by
  let ctx := PhysicalCtx caller noQuantum m ell width
  let code := program caller noQuantum m ell (width + 1) generator target modulus
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let record := sourceFullRetainedRecord (ctx := ctx) chosen.2.2.record (History := History)
  let part (original : Store ctx × (model.HiddenState × History)) (outcome : chosen.1) :=
    let op := referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome)
    op * (state.block original).matrix * op.conjTranspose
  have observed := reference_sum_of_records
    (Original := Store ctx × (model.HiddenState × History)) (Outcome := chosen.1)
    (Returned := Store ctx × (model.HiddenState × (History × code.Path)))
    (Local := ctx.register) (code.execute environment Reference state) record part
    (by
      intro result
      exact (chosen.2.2.blocks Reference (History := History) state result).trans
        (sum_condition_decisions _ _ _ _))
    (fun entry => weight entry.1) left right
  exact observed

/-- The legal integer inputs are read from their actual lifted cells. -/
def MemberInput (unit targetUnit : (ZMod sourceModulus.toNat)ˣ)
    (store : Store (PhysicalCtx caller noQuantum m ell width)) : Prop :=
  (store.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat =
      sourceModulus.toNat ∧
    (store.read (Stream.input caller noQuantum m ell (width + 1) generator)).toNat =
      (unit : ZMod sourceModulus.toNat).val ∧
    (store.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat =
      (targetUnit : ZMod sourceModulus.toNat).val

omit [NeZero sourceModulus.toNat] in
private lemma member_seeded_block {Reference : Register} {History : Type} [Fintype History]
    (state : State (PhysicalCtx caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) state)
    (entry : Store (PhysicalCtx caller noQuantum m ell width) × (model.HiddenState × Unit)) :
    let compressed := state.mapHistory (fun record => (record.1, ()))
    (compressed.block entry).matrix =
      (BasisReference.target (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat)
        (comparisonReferenceDensity (compressed.block entry))).matrix := by
  dsimp only
  ext ⟨left, leftRef⟩ ⟨right, rightRef⟩
  have atSeed :
      (comparisonReferenceDensity
        ((state.mapHistory (fun record => (record.1, ()))).block entry)).matrix leftRef rightRef =
        (state.filterClassical (fun original => original.1 = entry.1)).quantumMarginal.matrix
          (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat, leftRef)
          (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat, rightRef) := by
    simp only [comparisonReferenceDensity, DensityOperator.marginalLeft_matrix,
      DensityOperator.reindex_entry,
      comparison_compressed_block caller noQuantum m ell (width + 1) state entry]
    exact BasisSeeded.reference_entry _ state seeded entry.1 leftRef rightRef
  rw [BasisReference.target_entry, atSeed,
    comparison_compressed_block caller noQuantum m ell (width + 1) state entry]
  exact seeded entry.1 left right leftRef rightRef

private lemma comparison_density_entry {Local Reference : Register}
    (density : DensityOperator (Local.prod Reference)) (left right : Reference.Index) :
    (comparisonReferenceDensity density).matrix left right =
      ∑ basis : Local.Index, density.matrix (basis, left) (basis, right) := by
  simp only [comparisonReferenceDensity, DensityOperator.marginalLeft_matrix,
    DensityOperator.reindex_entry]
  rfl

private lemma weighted_canonical_fiber {Outcome Tag : Type}
    [Fintype Outcome] [Fintype Tag] [DecidableEq Tag]
    (tag : Outcome → Tag) (observe : Tag → ℂ) (actual weight : Outcome → ℂ)
    (expected : Tag → ℂ) (reference : ℂ)
    (branches : ∀ outcome, actual outcome = observe (tag outcome) * weight outcome * reference)
    (fibers : ∀ readout,
      (∑ outcome, if tag outcome = readout then weight outcome else 0) = expected readout) :
    (∑ outcome, actual outcome) = (∑ readout, observe readout * expected readout) * reference := by
  simp only [branches, ← Finset.sum_mul]
  rw [sum_weighted_tags tag observe]
  simp only [fibers]

private lemma member_record_outcome {Reference : Register}
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (seed : (PhysicalCtx caller noQuantum m ell width).register.Index)
    (density : DensityOperator Reference)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index)
    (outcome : (actual caller noQuantum m ell (width + 1) generator target modulus environment).1) :
    let ctx := PhysicalCtx caller noQuantum m ell width
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    let op := referenceLift Reference (chosen.2.2.operator before outcome)
    let tag := jointTags caller noQuantum m ell (width + 1) generator target modulus environment
      outcome
    weight (chosen.2.2.record before outcome).1.1 *
      (∑ basis : ctx.register.Index,
        (op * (BasisReference.target seed density).matrix * op.conjTranspose)
          (basis, left) (basis, right)) =
      weight (memberReadoutStore caller noQuantum m ell (width + 1) before.1 tag) *
        ((∑ basis : ctx.register.Index,
          ‖chosen.2.2.operator before outcome basis seed‖ ^ 2 : ℝ) : ℂ) *
          density.matrix left right := by
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  have returned := actual_result_store caller noQuantum m ell width generator target modulus
    environment before outcome
  have trace := sandwich_reference_entry (chosen.2.2.operator before outcome)
    seed density left right
  dsimp only
  rw [returned, trace, mul_assoc]

private lemma member_outcome_weight_complex
    (positive : 0 < sourceModulus.toNat) (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
    (unit targetUnit : (ZMod sourceModulus.toNat)ˣ)
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (legal : MemberInput caller noQuantum m ell width generator target modulus sourceModulus
      unit targetUnit before.1)
    {Reference : Register} (left : Reference.Index) (readout : MemberReadouts m ell) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    (∑ outcome : chosen.1,
      if jointTags caller noQuantum m ell (width + 1) generator target modulus environment
        outcome = readout then
        (↑(‖observedWord caller noQuantum m ell width generator target modulus environment
          before sourceModulus positive fitted Reference left outcome‖ ^ 2) : ℂ)
      else 0) =
      (memberFourierWeight m ell wordWidth sourceModulus unit targetUnit
        (measuredMemberFrequencies m ell readout).1
        (measuredMemberFrequencies m ell readout).2 : ℂ) := by
  obtain ⟨nValue, gValue, tValue⟩ := legal
  let targetRead := (before.1.read (Stream.input caller noQuantum m ell
    (width + 1) target)).toNat
  have readTarget : targetRead = (targetUnit : ZMod sourceModulus.toNat).val := tValue
  have coprime : Nat.Coprime targetRead sourceModulus.toNat := by
    rw [readTarget]
    exact ZMod.val_coe_unit_coprime targetUnit
  have sameUnit : ModularMultiplication.unitOfCoprime coprime = targetUnit := by
    apply Units.ext
    rw [ModularMultiplication.unitOfCoprime_coe]
    rw [readTarget, ZMod.natCast_zmod_val]
  have sum := actual_canonical_fiber_weight caller noQuantum m ell width generator target
    modulus environment before sourceModulus positive fitted unit nValue gValue coprime
    Reference left readout
  rw [sameUnit] at sum
  have complexSum := congrArg (fun value : ℝ => (value : ℂ)) sum
  simpa only [Complex.ofReal_sum, apply_ite (fun value : ℝ => (value : ℂ)),
    Complex.ofReal_zero] using complexSum

private def memberOutcomeNorm
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (seed : (PhysicalCtx caller noQuantum m ell width).register.Index)
    (outcome : (actual caller noQuantum m ell (width + 1) generator target modulus
      environment).1) : ℝ :=
  let ctx := PhysicalCtx caller noQuantum m ell width
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  letI : Fintype chosen.1 := chosen.2.1
  let operator : HilbertOperator ctx.register := chosen.2.2.operator before outcome
  ∑ basis : ctx.register.Index, ‖operator basis seed‖ ^ 2

private lemma member_outcome_norm_fiber
    (positive : 0 < sourceModulus.toNat) (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
    (unit targetUnit : (ZMod sourceModulus.toNat)ˣ)
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (legal : MemberInput caller noQuantum m ell width generator target modulus sourceModulus
      unit targetUnit before.1)
    {Reference : Register} (left : Reference.Index) (readout : MemberReadouts m ell) :
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    (∑ outcome : chosen.1,
      if jointTags caller noQuantum m ell (width + 1) generator target modulus environment
        outcome = readout then
        (memberOutcomeNorm caller noQuantum m ell width generator target modulus environment before
          (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) outcome : ℂ)
      else 0) =
      (memberFourierWeight m ell wordWidth sourceModulus unit targetUnit
        (measuredMemberFrequencies m ell readout).1
        (measuredMemberFrequencies m ell readout).2 : ℂ) := by
  let ctx := PhysicalCtx caller noQuantum m ell width
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let seed := readoutSeed caller noQuantum m ell width sourceModulus.toNat positive fitted
  have law := member_outcome_weight_complex caller noQuantum m ell width generator target
    modulus environment sourceModulus positive fitted unit targetUnit before legal
    (Reference := Reference) left readout
  dsimp only at law ⊢
  refine Eq.trans ?_ law
  apply Finset.sum_congr rfl
  intro outcome _
  let operator : HilbertOperator ctx.register := chosen.2.2.operator before outcome
  let coefficient (atSeed : ctx.register.Index) :=
    memberOutcomeNorm caller noQuantum m ell width generator target modulus environment
      before atSeed outcome
  have seeded := readout_seed_prepared caller noQuantum m ell width
    sourceModulus.toNat positive fitted
  have coeff := (congrArg coefficient seeded.symm).trans
    (observed_word_local_norm (Local := ctx.register) (Reference := Reference)
      operator seed left).symm
  exact congrArg (fun value : ℝ =>
    if jointTags caller noQuantum m ell (width + 1) generator target modulus environment
      outcome = readout then (value : ℂ) else 0) coeff

private lemma member_record_reference_sum
    (positive : 0 < sourceModulus.toNat) (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
    (unit targetUnit : (ZMod sourceModulus.toNat)ˣ)
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (legal : MemberInput caller noQuantum m ell width generator target modulus sourceModulus
      unit targetUnit before.1) {Reference : Register} (density : DensityOperator Reference)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index) :
    let seed := preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat
    memberTrace caller noQuantum m ell width generator target modulus environment
        before weight left right (BasisReference.target seed density).matrix =
      memberStoreWeight caller noQuantum m ell width sourceModulus unit targetUnit
        weight before.1 * density.matrix left right := by
  let ctx := PhysicalCtx caller noQuantum m ell width
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let seed := preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat
  let tag : chosen.1 → MemberReadouts m ell :=
    jointTags caller noQuantum m ell (width + 1) generator target modulus environment
  let branchWeight (outcome : chosen.1) : ℂ :=
    memberOutcomeNorm caller noQuantum m ell width generator target modulus environment
      before seed outcome
  let observe (readout : MemberReadouts m ell) := weight
    (memberReadoutStore caller noQuantum m ell (width + 1) before.1 readout)
  let actualTerm (outcome : chosen.1) : ℂ :=
    let op := referenceLift Reference (chosen.2.2.operator before outcome)
    weight (chosen.2.2.record before outcome).1.1 *
      (∑ basis : ctx.register.Index,
        (op * (BasisReference.target seed density).matrix * op.conjTranspose)
          (basis, left) (basis, right))
  let ideal (readout : MemberReadouts m ell) : ℂ :=
    memberFourierWeight m ell wordWidth sourceModulus unit targetUnit
      (measuredMemberFrequencies m ell readout).1 (measuredMemberFrequencies m ell readout).2
  have perOutcome (outcome : chosen.1) :
      actualTerm outcome = observe (tag outcome) * branchWeight outcome *
        density.matrix left right :=
    member_record_outcome caller noQuantum m ell width generator target modulus environment
      before seed density weight left right outcome
  have fiber (readout : MemberReadouts m ell) :
      (∑ outcome : chosen.1, if tag outcome = readout then branchWeight outcome else 0) =
        ideal readout :=
    member_outcome_norm_fiber caller noQuantum m ell width generator target modulus
      environment sourceModulus positive fitted unit targetUnit before legal
      (Reference := Reference) left readout
  change (∑ outcome : chosen.1, actualTerm outcome) =
    (∑ readout, observe readout * ideal readout) * density.matrix left right
  exact weighted_canonical_fiber tag observe actualTerm branchWeight ideal
    (density.matrix left right) perOutcome fiber

private lemma sandwich_bigsum_zero {Local Reference : Register} {Outcome : Type}
    [Fintype Outcome] (operator : Outcome → HilbertOperator Local) (weight : Outcome → ℂ)
    (left right : Reference.Index) :
    (∑ outcome,
      let op := referenceLift Reference (operator outcome)
      weight outcome * (∑ basis : Local.Index,
        (op * 0 * op.conjTranspose) (basis, left) (basis, right))) = 0 := by
  simp only [Matrix.zero_mul, Matrix.zero_apply, Finset.sum_const_zero, mul_zero]

private lemma weighted_trace_zero {Local Reference : Register}
    (matrix : HilbertOperator (Local.prod Reference)) (zero : matrix = 0)
    (weight : ℂ) (left right : Reference.Index) :
    (∑ basis : Local.Index, weight * matrix (basis, left) (basis, right)) = 0 := by
  rw [zero]
  simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

private lemma member_trace_zero {Reference : Register}
    (before : Store (PhysicalCtx caller noQuantum m ell width) × model.HiddenState)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index) :
    memberTrace caller noQuantum m ell width generator target modulus environment
      (Reference := Reference) before weight left right 0 = 0 := by
  let ctx := PhysicalCtx caller noQuantum m ell width
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let operator (outcome : chosen.1) := chosen.2.2.operator before outcome
  let observe (outcome : chosen.1) := weight (chosen.2.2.record before outcome).1.1
  exact sandwich_bigsum_zero (Local := ctx.register) (Reference := Reference)
    operator observe left right

private lemma trace_eq_of_zero_block {Local Reference : Register}
    (trace : HilbertOperator (Local.prod Reference) → ℂ) (traceZero : trace 0 = 0)
    (block : DensityOperator (Local.prod Reference))
    (empty : block = DensityOperator.zero (Local.prod Reference))
    (weight : ℂ) (left right : Reference.Index) :
    trace block.matrix =
      ∑ basis : Local.Index, weight * block.matrix (basis, left) (basis, right) :=
  let zero : block.matrix = 0 := (congrArg DensityOperator.matrix empty).trans rfl
  ((congrArg trace zero).trans traceZero).trans
    (weighted_trace_zero block.matrix zero weight left right).symm

private lemma compressed_member_reference_kernel (positive : 0 < sourceModulus.toNat)
    (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
    (generatorAt targetAt : Store (PhysicalCtx caller noQuantum m ell width) →
      (ZMod sourceModulus.toNat)ˣ) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (PhysicalCtx caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) state)
    (legal : ∀ entry, 0 < (state.block entry).mass →
      MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        (generatorAt entry.1) (targetAt entry.1) entry.1)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index) :
    let compressed := state.mapHistory (fun record => (record.1, ()))
    ExecutionState.referenceFiberSum
        ((program caller noQuantum m ell (width + 1) generator target modulus).execute
          environment Reference compressed)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum compressed (fun entry _ =>
        memberStoreWeight caller noQuantum m ell width sourceModulus (generatorAt entry.1)
          (targetAt entry.1) weight entry.1) left right := by
  intro compressed
  let ctx := PhysicalCtx caller noQuantum m ell width
  let eval (store : Store ctx) := memberStoreWeight caller noQuantum m ell width sourceModulus
    (generatorAt store) (targetAt store) weight store
  have recorded := member_actual_reference_sum caller noQuantum m ell width generator target
    modulus environment compressed weight left right
  rw [recorded]
  unfold ExecutionState.referenceFiberSum
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro entry _
  let trace := memberTrace caller noQuantum m ell width generator target modulus environment
    (entry.1, entry.2.1) weight left right
  by_cases active : 0 < (compressed.block entry).mass
  · let inputSpec (store : Store ctx) :=
      MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        (generatorAt store) (targetAt store) store
    have supported : inputSpec entry.1 := State.supported_store_mapHistory state
      (fun (record : model.HiddenState × History) => (record.1, ())) inputSpec legal entry active
    let density : DensityOperator Reference := comparisonReferenceDensity (compressed.block entry)
    have block := member_seeded_block caller noQuantum m ell width sourceModulus state seeded entry
    have referenceEntry := comparison_density_entry (Local := ctx.register)
      (Reference := Reference) (compressed.block entry) left right
    let unit := generatorAt entry.1
    let targetUnit := targetAt entry.1
    let before := (entry.1, entry.2.1)
    have input : MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        unit targetUnit before.1 := supported
    have observed := member_record_reference_sum caller noQuantum m ell width generator target
      modulus environment sourceModulus positive fitted unit targetUnit before input
      (Reference := Reference) density weight left right
    have rightSide : eval entry.1 * density.matrix left right =
        ∑ basis : ctx.register.Index,
          eval entry.1 * (compressed.block entry).matrix (basis, left) (basis, right) :=
      (congrArg (fun x : ℂ => eval entry.1 * x) referenceEntry).trans (Finset.mul_sum ..)
    exact (congrArg trace block).trans (observed.trans rightSide)
  · have empty := compressed.block_eq_zero_of_mass_eq_zero entry
      (le_antisymm (le_of_not_gt active) (compressed.block entry).mass_nonneg)
    have traceZero := member_trace_zero caller noQuantum m ell width generator target modulus
      environment (Reference := Reference) (entry.1, entry.2.1) weight left right
    exact trace_eq_of_zero_block (Local := ctx.register) (Reference := Reference)
      trace traceZero (compressed.block entry) empty (eval entry.1) left right

/-- Each actual input Store determines its original chronological law and reference weight. -/
lemma actual_seeded_reference_kernel (positive : 0 < sourceModulus.toNat)
    (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
    (generatorAt targetAt : Store (PhysicalCtx caller noQuantum m ell width) →
      (ZMod sourceModulus.toNat)ˣ) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (PhysicalCtx caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) state)
    (legal : ∀ entry, 0 < (state.block entry).mass →
      MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        (generatorAt entry.1) (targetAt entry.1) entry.1)
    (weight : Store (PhysicalCtx caller noQuantum m ell width) → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((program caller noQuantum m ell (width + 1) generator target modulus).execute
          environment Reference state)
        (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ =>
        memberStoreWeight caller noQuantum m ell width sourceModulus (generatorAt entry.1)
          (targetAt entry.1) weight entry.1) left right := by
  let ctx := PhysicalCtx caller noQuantum m ell width
  let code := program caller noQuantum m ell (width + 1) generator target modulus
  let compressed := state.mapHistory (fun record => (record.1, ()))
  let eval (store : Store ctx) := memberStoreWeight caller noQuantum m ell width sourceModulus
    (generatorAt store) (targetAt store) weight store
  have history := Circuit.execute_mapHistory code environment Reference state (fun _ => ())
  change ExecutionState.referenceFiberSum (code.execute environment Reference state)
    (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => eval entry.1) left right
  have observer : ExecutionState.referenceFiberSum (code.execute environment Reference compressed)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum (code.execute environment Reference state)
        (fun entry _ => weight entry.1) left right := by
    rw [show compressed = state.mapHistory (fun record => (record.1, ())) from rfl, history]
    simp only [State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  have source : ExecutionState.referenceFiberSum compressed (fun entry _ => eval entry.1)
      left right = ExecutionState.referenceFiberSum state (fun entry _ => eval entry.1)
        left right := by
    simp only [compressed, State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  rw [← observer, ← source]
  exact compressed_member_reference_kernel caller noQuantum m ell width generator target
    modulus environment sourceModulus positive fitted generatorAt targetAt state seeded legal
    weight left right

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
