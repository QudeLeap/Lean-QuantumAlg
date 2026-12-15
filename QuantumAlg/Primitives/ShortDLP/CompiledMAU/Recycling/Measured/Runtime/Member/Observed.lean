/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Basic
import all QuantumAlg.Core.Execution.Instrument.Remap
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Preparation.Comparison
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Terminal
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Born

/-!
# The actual member readout with its original reference density

The observed output block sums every actual retained outcome that writes
the specified chronological bits. Contracting only the local physical
register recovers the complete original reference coefficient.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators Kronecker

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev ReadoutCtx := Ctx caller noQuantum m ell (width + 1)

private abbrev readoutSeed (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) :
    (ReadoutCtx caller noQuantum m ell width).register.Index :=
  EncodedPower.wordEmbedding (ReadoutCtx caller noQuantum m ell width) (width + 1)
    (context_wires caller noQuantum m ell (width + 1))
    (0, Stream.canonicalWord (width + 1) N fitted (Stream.unitSource N positive 1))

/-- The observed identity column uses the same full physical label as the paid loader. -/
lemma readout_seed_prepared (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) :
    readoutSeed caller noQuantum m ell width N positive fitted =
      preparedSeed caller noQuantum m ell (width + 1) N := by
  let input := Stream.canonicalWord (width + 1) N fitted (Stream.unitSource N positive 1)
  have word : BitVec.ofFin input = BitVec.ofNat (width + 1) (1 % N) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofFin, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt 1 positive) fitted)]
    exact Stream.unitSource_one N positive
  change Placement.basis caller noQuantum m ell (width + 1)
    ((Physical.qubits (width + 1)).basisEquiv.symm
      (Physical.cleanLabel (width + 1) false (BitVec.ofFin input))) = _
  simp only [word, preparedSeed, seedLabel]

private lemma readout_value_injective (old : Store (ReadoutCtx caller noQuantum m ell width)) :
    Function.Injective (memberReadoutValue m ell) := by
  intro first second equal
  have packed := congrArg (Packing.packedReadoutValue m ell) equal
  rw [measuredPackedReadout_terminal caller noQuantum m ell (width + 1) old first,
    measuredPackedReadout_terminal caller noQuantum m ell (width + 1) old second] at packed
  exact (measuredMemberTerminalEquiv m ell (width + 1)).injective
    (CShape.Value.bits.inj packed)

private lemma observed_word_local_norm {Local Reference : Register}
    (operator : HilbertOperator Local) (seed : Local.Index) (reference : Reference.Index) :
    ‖(referenceLift Reference operator).applyVec
        (NormalizedVector.ket (R := Local.prod Reference) (seed, reference) :
          HilbertVector (Local.prod Reference))‖ ^ 2 =
      ∑ basis : Local.Index, ‖operator basis seed‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  change (∑ entry : Local.Index × Reference.Index,
    ‖(referenceLift Reference operator).applyVec
      (NormalizedVector.ket (R := Local.prod Reference) (seed, reference) :
        HilbertVector (Local.prod Reference)) entry‖ ^ 2) = _
  simp only [Fintype.sum_prod_type, HilbertOperator.applyVec_ket, referenceLift, mul_ite,
    mul_one, mul_zero, apply_ite (fun value : Complex => ‖value‖ ^ 2), norm_zero,
    zero_pow (by decide : 2 ≠ 0), Fintype.sum_ite_eq']

private lemma sandwich_reference_entry {Local Reference : Register}
    (operator : HilbertOperator Local) (seed : Local.Index)
    (reference : DensityOperator Reference) (left right : Reference.Index) :
    let lifted := referenceLift Reference operator
    (∑ basis : Local.Index,
      (lifted * (BasisReference.target seed reference).matrix * lifted.conjTranspose)
        (basis, left) (basis, right)) =
      ((∑ basis : Local.Index, ‖operator basis seed‖ ^ 2 : ℝ) : ℂ) *
        reference.matrix left right := by
  have lift : referenceLift Reference operator =
      operator ⊗ₖ (1 : HilbertOperator Reference) := by
    ext row col
    change operator row.1 col.1 * (if row.2 = col.2 then 1 else 0) =
      operator row.1 col.1 * (1 : HilbertOperator Reference) row.2 col.2
    rw [Matrix.one_apply]
  dsimp only
  rw [lift, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro basis _
  refine (comparison_tensor_seed operator seed reference basis basis left right).trans ?_
  have norm : operator basis seed * star (operator basis seed) =
      ((‖operator basis seed‖ ^ 2 : ℝ) : ℂ) := by
    simpa only [Complex.star_def, Complex.ofReal_pow] using
      Complex.mul_conj' (operator basis seed)
  rw [mul_right_comm, norm]

private def singleInputState {Record : Type} [Fintype Record] {R : Register}
    (input : Record) (density : DensityOperator R) : ExecutionState Record R :=
  @ExecutionState.ofValue Record _ R (Classical.decEq Record) input density

private lemma single_record_readout {Original Outcome Intermediate Value Tag : Type}
    [Fintype Original] [Fintype Outcome] [Fintype Intermediate] [Fintype Value]
    {R : Register} [DecidableEq Intermediate] [DecidableEq Value] [DecidableEq Tag]
    (input : Original) (density : DensityOperator R)
    (operators : Original → Outcome → HilbertOperator R)
    (output : ExecutionState Intermediate R) (record : Original → Outcome → Intermediate)
    (read : Intermediate → Value) (value : Value) (tag : Outcome → Tag) (wanted : Tag)
    (readback : ∀ outcome, read (record input outcome) = value ↔ tag outcome = wanted)
    (actualBlocks : ∀ result, (output.block result).matrix =
      ∑ original, ∑ outcome,
        if record original outcome = result then operators original outcome *
          ((singleInputState input density).block original).matrix *
          (operators original outcome).conjTranspose else 0) :
    ((output.mapClassical read).block value).matrix =
      ∑ outcome, if tag outcome = wanted then
        operators input outcome * density.matrix * (operators input outcome).conjTranspose
        else 0 := by
  rw [mapClassical_retained_matrix output record _ actualBlocks read value,
    Finset.sum_eq_single input]
  · apply Finset.sum_congr rfl
    intro outcome _
    simp only [readback outcome, singleInputState, ExecutionState.ofValue_block, ite_true]
  · intro original _ different
    simp only [singleInputState, ExecutionState.ofValue_block, different, ite_false,
      DensityOperator.zero_matrix, Matrix.mul_zero, Matrix.zero_mul, ite_self,
      Finset.sum_const_zero]
  · simp

private lemma recorded_single_readout
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    {code : Circuit (.quantum gates oracles operations services) ctx ctx true}
    {environment : (ExecutionModel.quantum gates oracles operations services).Environment}
    {Outcome Value Tag History : Type} [Fintype Outcome] [Fintype Value] [Fintype History]
    [DecidableEq Value] [DecidableEq Tag]
    (chosen : RecordedInstrument code Outcome environment) (Reference : Register)
    (initial : Store ctx × (services.HiddenState × History))
    (density : DensityOperator (ctx.register.prod Reference))
    (read : Store ctx × (services.HiddenState × (History × code.Path)) → Value)
    (value : Value) (tag : Outcome → Tag) (wanted : Tag)
    (readback : ∀ outcome,
      read (sourceFullRetainedRecord chosen.record initial outcome) = value ↔
        tag outcome = wanted) :
    ((((code.execute environment Reference (singleInputState initial density))).mapClassical
      read).block value).matrix =
      ∑ outcome, if tag outcome = wanted then
        referenceLift Reference (chosen.operator (initial.1, initial.2.1) outcome) *
          density.matrix *
          (referenceLift Reference (chosen.operator (initial.1, initial.2.1) outcome)).conjTranspose
        else 0 := by
  let Old := Store ctx × (services.HiddenState × History)
  let System := ctx.register.prod Reference
  let state : ExecutionState Old System := singleInputState initial density
  let operator := fun incoming : Old => fun outcome : Outcome =>
    referenceLift Reference (chosen.operator (incoming.1, incoming.2.1) outcome)
  let output := code.execute environment Reference state
  have mapped := single_record_readout
    (Original := Store ctx × (services.HiddenState × History)) (Outcome := Outcome)
    (Intermediate := Store ctx × (services.HiddenState × (History × code.Path))) (R := System)
    initial density operator output
    (sourceFullRetainedRecord (ctx := ctx) (services := services) chosen.record
      (History := History)) read value tag wanted readback
    (by
      intro result
      exact (chosen.blocks Reference (History := History) state result).trans
        (sum_condition_decisions _ _ _ _))
  exact mapped

private lemma contract_readout_fiber {Local Reference : Register} {Outcome Tag : Type}
    [Fintype Outcome] [DecidableEq Tag] (operator : Outcome → HilbertOperator Local)
    (tag : Outcome → Tag) (wanted : Tag) (seed : Local.Index)
    (reference : DensityOperator Reference) (left right : Reference.Index)
    (weight : Outcome → ℝ) (expected : ℝ)
    (norms : ∀ outcome, (∑ b : Local.Index, ‖operator outcome b seed‖ ^ 2) = weight outcome)
    (fiber : (∑ outcome, if tag outcome = wanted then weight outcome else 0) = expected) :
    (∑ basis : Local.Index, (∑ outcome, if tag outcome = wanted then
      referenceLift Reference (operator outcome) * (BasisReference.target seed reference).matrix *
      (referenceLift Reference (operator outcome)).conjTranspose else 0)
        (basis, left) (basis, right)) = (expected : ℂ) * reference.matrix left right := by
  simp only [Matrix.sum_apply]
  rw [Finset.sum_comm, ← fiber, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro outcome _
  by_cases hit : tag outcome = wanted
  · simp only [hit, ite_true]
    rw [sandwich_reference_entry, norms]
  · simp only [hit, ite_false, Matrix.zero_apply, Finset.sum_const_zero,
      Complex.ofReal_zero, zero_mul]

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  (before : Store (ReadoutCtx caller noQuantum m ell width) × model.HiddenState)
  {wordWidth : Nat} (sourceModulus : BitVec wordWidth) [NeZero sourceModulus.toNat]

private lemma actual_readout_matrix
    {Reference : Register} (seed : (ReadoutCtx caller noQuantum m ell width).register.Index)
    (reference : DensityOperator Reference) {History : Type} [Fintype History] (history : History)
    (wanted : MemberReadouts m ell) :
    let code := program caller noQuantum m ell (width + 1) generator target modulus
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    let density := BasisReference.target seed reference
    let original := (before.1, (before.2, history))
    let read := fun entry : Store (ReadoutCtx caller noQuantum m ell width) ×
        (model.HiddenState × (History × code.Path)) =>
      (resultRead caller noQuantum m ell (width + 1)).eval entry.1
    let tag := jointTags caller noQuantum m ell (width + 1) generator target modulus environment
    (((code.execute environment Reference (singleInputState original density)).mapClassical
        read).block (memberReadoutValue m ell wanted)).matrix =
      ∑ outcome : chosen.1, if tag outcome = wanted then
        referenceLift Reference (chosen.2.2.operator before outcome) * density.matrix *
          (referenceLift Reference (chosen.2.2.operator before outcome)).conjTranspose
        else 0 := by
  let ctx := ReadoutCtx caller noQuantum m ell width
  let code := program caller noQuantum m ell (width + 1) generator target modulus
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let density := BasisReference.target seed reference
  let original : Store ctx × (model.HiddenState × History) := (before.1, (before.2, history))
  let read := fun entry : Store ctx × (model.HiddenState × (History × code.Path)) =>
    (resultRead caller noQuantum m ell (width + 1)).eval entry.1
  let tag : chosen.1 → MemberReadouts m ell :=
    jointTags caller noQuantum m ell (width + 1) generator target modulus environment
  let record := sourceFullRetainedRecord (History := History) chosen.2.2.record
  have equation (outcome : chosen.1) :
      read (record original outcome) = memberReadoutValue m ell (tag outcome) :=
    actual_result_read caller noQuantum m ell width generator target modulus
      environment before outcome
  have readback (outcome : chosen.1) :
      read (record original outcome) = memberReadoutValue m ell wanted ↔ tag outcome = wanted :=
    ⟨fun equal => readout_value_injective caller noQuantum m ell width before.1
      ((equation outcome).symm.trans equal),
      fun equal => (equation outcome).trans (congrArg (memberReadoutValue m ell) equal)⟩
  exact recorded_single_readout chosen.2.2 Reference original density read
    (memberReadoutValue m ell wanted) tag wanted readback

/-- The real Store read has the original joint coefficient beside any input reference density. -/
lemma actual_readout_reference_entry (positive : 0 < sourceModulus.toNat)
    (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1)) (unit : (ZMod sourceModulus.toNat)ˣ)
    (modulusValue :
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat =
        sourceModulus.toNat)
    (baseValue :
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) generator)).toNat =
        (unit : ZMod sourceModulus.toNat).val)
    (coprime : Nat.Coprime
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat
      sourceModulus.toNat)
    {Reference : Register} (reference : DensityOperator Reference)
    {History : Type} [Fintype History] (history : History)
    (wanted : MemberReadouts m ell) (left right : Reference.Index) :
    let seed := readoutSeed caller noQuantum m ell width sourceModulus.toNat positive fitted
    let code := program caller noQuantum m ell (width + 1) generator target modulus
    let state := singleInputState (before.1, (before.2, history))
      (BasisReference.target seed reference)
    let output := (code.execute environment Reference state).mapClassical
      (fun entry => (resultRead caller noQuantum m ell (width + 1)).eval entry.1)
    (∑ basis : (ReadoutCtx caller noQuantum m ell width).register.Index,
      (output.block (memberReadoutValue m ell wanted)).matrix (basis, left) (basis, right)) =
      (memberFourierWeight m ell wordWidth sourceModulus unit
        (ModularMultiplication.unitOfCoprime coprime) (measuredMemberFrequencies m ell wanted).1
        (measuredMemberFrequencies m ell wanted).2 : ℂ) * reference.matrix left right := by
  dsimp only
  let seed := readoutSeed caller noQuantum m ell width sourceModulus.toNat positive fitted
  let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
  let : Fintype chosen.1 := chosen.2.1
  let tag := jointTags caller noQuantum m ell (width + 1) generator target modulus environment
  let operator := chosen.2.2.operator before
  let weight : chosen.1 → ℝ := fun outcome =>
    ‖observedWord caller noQuantum m ell width generator target modulus environment before
      sourceModulus positive fitted Reference left outcome‖ ^ 2
  let ideal : ℝ := memberFourierWeight m ell wordWidth sourceModulus unit
    (ModularMultiplication.unitOfCoprime coprime) (measuredMemberFrequencies m ell wanted).1
    (measuredMemberFrequencies m ell wanted).2
  have matrix := actual_readout_matrix caller noQuantum m ell width generator target modulus
    environment before seed reference history wanted
  have fiber := actual_canonical_fiber_weight caller noQuantum m ell width generator target
    modulus environment before sourceModulus positive fitted unit modulusValue baseValue coprime
    Reference left wanted
  have norms : ∀ outcome : chosen.1, (∑ b, ‖operator outcome b seed‖ ^ 2) = weight outcome :=
    fun outcome => (observed_word_local_norm (operator outcome) seed left).symm
  have contraction := contract_readout_fiber operator tag wanted seed reference left right
    weight ideal norms fiber
  have traced := congrArg (fun block : HilbertOperator
      ((ReadoutCtx caller noQuantum m ell width).register.prod Reference) =>
    ∑ basis, block (basis, left) (basis, right)) matrix
  exact traced.trans contraction

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
