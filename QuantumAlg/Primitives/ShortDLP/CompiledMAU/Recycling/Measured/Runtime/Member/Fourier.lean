/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Base.Gate.SupportHybrid
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Member.Contraction
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.TaggedKernel
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Units
import Mathlib.Tactic.Ring

/-!
# Original Fourier source on the actual residue coordinates

The physical two-stream kernel restricted to the encoded units intertwines
the original source amplitudes. The identity includes zeros outside the
encoded units and retains the chronological order of the two measurements.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution QuantumFourierTransform.Semiclassical
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators Kronecker

variable {wordWidth : Nat} (modulus : BitVec wordWidth) [NeZero modulus.toNat]
  (positive : 0 < modulus.toNat)

/-- Place the old logical unit indexes in the actual canonical residue coordinates. -/
def residueEmbedding :
    Matrix (Fin modulus.toNat) (Recycling.Carrier.units modulus.toNat).Index Complex :=
  fun row seed => if row = Stream.unitSource modulus.toNat positive seed then 1 else 0

private lemma mul_residueEmbedding_entry
    (matrix : Matrix (Fin modulus.toNat) (Fin modulus.toNat) Complex)
    (row : Fin modulus.toNat) (seed : (Recycling.Carrier.units modulus.toNat).Index) :
    (matrix * residueEmbedding modulus positive) row seed =
      matrix row (Stream.unitSource modulus.toNat positive seed) := by
  simp only [Matrix.mul_apply, residueEmbedding, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq']

private lemma mul_translation_entry
    (matrix : Matrix (Fin modulus.toNat) (Recycling.Carrier.units modulus.toNat).Index Complex)
    (unit : (ZMod modulus.toNat)ˣ) (row : Fin modulus.toNat)
    (seed : (Recycling.Carrier.units modulus.toNat).Index) :
    (matrix * (unitTranslation modulus unit :
      HilbertOperator (Recycling.Carrier.units modulus.toNat))) row seed =
      matrix row (unit * seed) := by
  simp only [Matrix.mul_apply, unitTranslation, UnitaryOperator.ofPerm_entry,
    Equiv.mulLeft_symm_apply, inv_mul_eq_iff_eq_mul, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq']

private lemma mul_halfSum_entry
    (matrix : Matrix (Fin modulus.toNat) (Recycling.Carrier.units modulus.toNat).Index Complex)
    (unit : (ZMod modulus.toNat)ˣ) (feedback : Complex) (measured : Fin 2)
    (row : Fin modulus.toNat) (seed : (Recycling.Carrier.units modulus.toNat).Index) :
    (matrix * Recycling.ControlKraus.halfSum
      (unitTranslation modulus unit : HilbertOperator (Recycling.Carrier.units modulus.toNat))
      feedback measured) row seed =
      ∑ bit : Fin 2, Stream.stageCoefficient 1 feedback measured bit *
        matrix row ((if bit = 0 then 1 else unit) * seed) := by
  rw [Recycling.ControlKraus.halfSum, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Stream.stageCoefficient_halfsum, ite_true, one_mul, show ¬(1 : Fin 2) = 0 by decide,
    ite_false]
  rw [mul_translation_entry modulus matrix unit row seed]
  ring

/-- The original chronological unit kernel before tensoring with an arbitrary reference. -/
private def exponentUnitKernel (unit : (ZMod modulus.toNat)ˣ) {bits : Nat}
    (record : Fin bits → Fin 2) :
    (remaining position : Nat) → position + remaining ≤ bits →
      HilbertOperator (Recycling.Carrier.units modulus.toNat)
  | 0, _, _ => 1
  | remaining + 1, position, _ =>
      let current : Fin bits := ⟨position, by omega⟩
      exponentUnitKernel unit record remaining (position + 1) (by omega) *
        Recycling.ControlKraus.halfSum
          (unitTranslation modulus (unit ^ (2 ^ current.rev.val)) :
            HilbertOperator (Recycling.Carrier.units modulus.toNat))
          (recordFeedbackScalar true record current position le_rfl) (record current)

private lemma source_references_product {Local : Register}
    (left right : HilbertOperator Local) (Reference : Register) :
    sourceWithReference (left * right) Reference =
      sourceWithReference left Reference * sourceWithReference right Reference := by
  simpa only [sourceWithReference_kronecker, Matrix.one_mul] using
    Matrix.mul_kronecker_mul left right (1 : HilbertOperator Reference)
      (1 : HilbertOperator Reference)

private lemma exponentUnitKernel_reference (unit : (ZMod modulus.toNat)ˣ) {bits : Nat}
    (Reference : Register) (record : Fin bits → Fin 2)
    (remaining position : Nat) (bounded : position + remaining ≤ bits) :
    sourceWithReference (exponentUnitKernel modulus unit record remaining position bounded)
      Reference =
      canonicalExponentSource modulus unit true Reference record remaining position bounded := by
  induction remaining generalizing position with
  | zero =>
      exact sourceWithReference_one _ _
  | succ remaining induction =>
      let current : Fin bits := ⟨position, by omega⟩
      let tail := exponentUnitKernel modulus unit record remaining (position + 1) (by omega)
      let step := Recycling.ControlKraus.halfSum
        (unitTranslation modulus (unit ^ (2 ^ current.rev.val)) :
          HilbertOperator (Recycling.Carrier.units modulus.toNat))
        (recordFeedbackScalar true record current position le_rfl) (record current)
      change sourceWithReference (tail * step) Reference =
        canonicalExponentSource modulus unit true Reference record remaining (position + 1)
          (by omega) * sourceWithReference step Reference
      exact (source_references_product tail step Reference).trans
        (congrArg (fun suffix => suffix * sourceWithReference step Reference)
          (induction (position + 1) (by omega)))

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private lemma taggedSuffixKernel_column
    (unit : (ZMod modulus.toNat)ˣ) {bits : Nat}
    (selection : Fin bits → Fin (resultBits m ell)) (separate : Function.Injective selection)
    (store : Store (context caller noQuantum m ell width)) (record : Fin bits → Fin 2)
    (remaining position : Nat) (bounded : position + remaining ≤ bits)
    (row : Fin modulus.toNat) (seed : (Recycling.Carrier.units modulus.toNat).Index) :
    taggedSuffixKernel caller noQuantum m ell width selection modulus.toNat positive unit
      remaining position bounded
      (Store.writePrefix
        (fun index => resultCell caller noQuantum m ell width (selection index))
        (fun index => .finite (record index)) store position (by omega))
      (readoutTail record remaining position bounded) row
      (Stream.unitSource modulus.toNat positive seed) =
      (residueEmbedding modulus positive *
        exponentUnitKernel modulus unit record remaining position bounded) row seed := by
  induction remaining generalizing position seed with
  | zero =>
      simp only [taggedSuffixKernel, exponentUnitKernel, Matrix.mul_one, Matrix.one_apply,
        residueEmbedding]
  | succ remaining induction =>
      let current : Fin bits := ⟨position, by omega⟩
      let output (index : Fin bits) := resultCell caller noQuantum m ell width (selection index)
      let loaded := Store.writePrefix output (fun index => .finite (record index)) store position
        (by omega)
      let next := taggedSuffixKernel caller noQuantum m ell width selection modulus.toNat positive
        unit remaining (position + 1) (by omega)
          (loaded.write (output current) (.finite (record current)))
          (readoutTail record remaining (position + 1) (by omega))
      let feedback := feedbackScalar caller noQuantum m ell width true output current
        position le_rfl loaded
      let expectedFeedback := recordFeedbackScalar true record current position le_rfl
      let power := unit ^ (2 ^ current.rev.val)
      let suffix := exponentUnitKernel modulus unit record remaining (position + 1) (by omega)
      let block := Recycling.ControlKraus.halfSum
        (unitTranslation modulus power : HilbertOperator (Recycling.Carrier.units modulus.toNat))
        expectedFeedback (record current)
      change (∑ bit : Fin 2, Stream.stageCoefficient 1 feedback (record current) bit *
        next row (Stream.movedSource modulus.toNat positive unit current.rev.val bit
          (Stream.unitSource modulus.toNat positive seed))) =
        (residueEmbedding modulus positive * (suffix * block)) row seed
      rw [← Matrix.mul_assoc]
      rw [mul_halfSum_entry modulus (residueEmbedding modulus positive * suffix) power
        expectedFeedback (record current) row seed]
      have sameFeedback : feedback = expectedFeedback :=
        feedbackScalar_after_prefix caller noQuantum m ell width true
          selection separate record store current position le_rfl
      rw [sameFeedback]
      apply Finset.sum_congr rfl
      intro bit _
      rw [Stream.movedSource_unit]
      exact congrArg
        (fun amplitude : Complex =>
          Stream.stageCoefficient 1 expectedFeedback (record current) bit * amplitude)
        (induction (position + 1) (by omega) ((if bit = 0 then 1 else power) * seed))

private lemma taggedSuffixKernel_full
    (unit : (ZMod modulus.toNat)ˣ) {bits : Nat}
    (selection : Fin bits → Fin (resultBits m ell)) (separate : Function.Injective selection)
    (store : Store (context caller noQuantum m ell width)) (readout : Bits bits) :
    taggedSuffixKernel caller noQuantum m ell width selection modulus.toNat positive unit
      bits 0 (by omega) store readout * residueEmbedding modulus positive =
      residueEmbedding modulus positive *
        exponentUnitKernel modulus unit (tupleCoordinates bits readout) bits 0 (by omega) := by
  ext row seed
  rw [mul_residueEmbedding_entry]
  have source := taggedSuffixKernel_column modulus positive caller noQuantum m ell width unit
    selection separate store (tupleCoordinates bits readout) bits 0 (by omega) row seed
  simpa only [readoutTail_all, Store.writePrefix] using source

private lemma sourceWithReference_injective (Local : Register) :
    Function.Injective (fun operator : HilbertOperator Local =>
      sourceWithReference operator (Qubits 1)) := by
  intro left right equal
  ext row column
  have atEntry := congrArg (fun operator : HilbertOperator (Local.prod (Qubits 1)) =>
    operator (row, 0) (column, 0)) equal
  simpa only [sourceWithReference, Matrix.one_apply, ite_true, mul_one] using atEntry

/-- The joint chronological frequency operator agrees on the entire embedded unit column. -/
lemma jointTaggedKernel_fourier (generator target : (ZMod modulus.toNat)ˣ)
    (store : Store (context caller noQuantum m ell width)) (readout : MemberReadouts m ell) :
    jointTaggedKernel caller noQuantum m ell width modulus.toNat positive generator target⁻¹
        store readout * residueEmbedding modulus positive =
      residueEmbedding modulus positive *
        memberFourierKraus m ell wordWidth modulus generator target
          (measuredMemberFrequencies m ell readout).1
          (measuredMemberFrequencies m ell readout).2 := by
  let afterFirst := exponentOutputStore caller noQuantum m ell width (Fin.castAdd ell)
    (ell + m) 0 (by omega) store readout.1
  have secondSeparate : Function.Injective (fun bit : Fin ell => Fin.natAdd (ell + m) bit) :=
    fun left right same => Fin.ext (Nat.add_left_cancel (congrArg Fin.val same))
  have first := taggedSuffixKernel_full modulus positive caller noQuantum m ell width generator
    (Fin.castAdd ell) (Fin.castAdd_injective _ _) store readout.1
  have second := taggedSuffixKernel_full modulus positive caller noQuantum m ell width target⁻¹
    (Fin.natAdd (ell + m)) secondSeparate afterFirst readout.2
  unfold jointTaggedKernel
  rw [Matrix.mul_assoc, first, ← Matrix.mul_assoc, second, Matrix.mul_assoc]
  apply congrArg (fun operator : HilbertOperator (Recycling.Carrier.units modulus.toNat) =>
    residueEmbedding modulus positive * operator)
  apply sourceWithReference_injective (Recycling.Carrier.units modulus.toNat)
  dsimp only
  rw [source_references_product, exponentUnitKernel_reference, exponentUnitKernel_reference]
  let frequency := measuredMemberFrequencies m ell readout
  have decoded : (frequencyBits (ell + m) frequency.1, frequencyBits ell frequency.2) = readout :=
    Prod.ext (Partner.qftPartner_frequencyBits_decode (ell + m) readout.1)
      (Partner.qftPartner_frequencyBits_decode ell readout.2)
  have original := canonicalMemberSource_fullFourier m ell wordWidth modulus generator target
    (Qubits 1) frequency.1 frequency.2
  rw [decoded] at original
  exact original

/-- On actual unit inputs the other physical residues carry zero coherent amplitude. -/
lemma jointTaggedKernel_fourier_column (generator target : (ZMod modulus.toNat)ˣ)
    (store : Store (context caller noQuantum m ell width)) (readout : MemberReadouts m ell)
    (row : Fin modulus.toNat) (seed : (Recycling.Carrier.units modulus.toNat).Index) :
    jointTaggedKernel caller noQuantum m ell width modulus.toNat positive generator target⁻¹
        store readout row (Stream.unitSource modulus.toNat positive seed) =
      (residueEmbedding modulus positive *
        memberFourierKraus m ell wordWidth modulus generator target
          (measuredMemberFrequencies m ell readout).1 (measuredMemberFrequencies m ell readout).2)
        row seed := by
  rw [← jointTaggedKernel_fourier modulus positive caller noQuantum m ell width generator target,
    mul_residueEmbedding_entry]

/-- Taking the squared norm on actual residues recovers the full original Born weight. -/
lemma jointTaggedKernel_seed_weight (generator target : (ZMod modulus.toNat)ˣ)
    (store : Store (context caller noQuantum m ell width)) (readout : MemberReadouts m ell) :
    (∑ row : Fin modulus.toNat,
      ‖jointTaggedKernel caller noQuantum m ell width modulus.toNat positive generator target⁻¹
        store readout row (Stream.unitSource modulus.toNat positive 1)‖ ^ 2) =
      memberFourierWeight m ell wordWidth modulus generator target
        (measuredMemberFrequencies m ell readout).1
        (measuredMemberFrequencies m ell readout).2 := by
  let unitIndex := Stream.unitSource modulus.toNat positive
  let frequency := measuredMemberFrequencies m ell readout
  let original := memberFourierKraus m ell wordWidth modulus generator target
    frequency.1 frequency.2
  let placed := residueEmbedding modulus positive * original
  have injective := Stream.unitSource_injective modulus.toNat positive
  have source (row : Fin modulus.toNat) :
      jointTaggedKernel caller noQuantum m ell width modulus.toNat positive generator target⁻¹
          store readout row (unitIndex 1) = placed row 1 :=
    jointTaggedKernel_fourier_column modulus positive caller noQuantum m ell width generator
      target store readout row 1
  have onUnit (unit : (Recycling.Carrier.units modulus.toNat).Index) :
      placed (unitIndex unit) 1 = original unit 1 := by
    change (∑ next, (if unitIndex unit = unitIndex next then (1 : Complex) else 0) *
      original next 1) = original unit 1
    rw [Finset.sum_eq_single unit]
    · simp only [ite_true, one_mul]
    · intro next _ distinct
      have outside : unitIndex unit ≠ unitIndex next :=
        fun same => distinct (injective same).symm
      simp only [outside, ite_false, zero_mul]
    · intro absent
      exact (absent (Finset.mem_univ unit)).elim
  have elsewhere (row : Fin modulus.toNat)
      (outside : row ∉ Finset.univ.image unitIndex) : placed row 1 = 0 := by
    rw [show placed = residueEmbedding modulus positive * original from rfl, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro unit _
    have different : row ≠ unitIndex unit := by
      intro hit
      exact outside (Finset.mem_image.mpr ⟨unit, Finset.mem_univ _, hit.symm⟩)
    change (if row = unitIndex unit then (1 : Complex) else 0) * original unit 1 = 0
    simp only [different, ite_false, zero_mul]
  calc
    _ = ∑ row : Fin modulus.toNat, ‖placed row 1‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro row _
      exact congrArg (fun value : Complex => ‖value‖ ^ 2) (source row)
    _ = ∑ row ∈ Finset.univ.image unitIndex, ‖placed row 1‖ ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro row _ outside
      rw [elsewhere row outside, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = _ := by
      rw [Finset.sum_image (fun _ _ _ _ same => injective same)]
      apply Finset.sum_congr rfl
      intro unit _
      exact congrArg (fun value : Complex => ‖value‖ ^ 2) (onUnit unit)

/-- Distinct actual residue coordinates preserve the norm of a complete reference column. -/
lemma sourceExpansion_norm_sq {ctx : RuntimeCtx .quantum} {physicalWidth N : Nat}
    (wires : (Physical.qubits physicalWidth).toQuantum.wires = ctx.quantumLayout.wires)
    (fitted : N ≤ 2 ^ physicalWidth) (Reference : Register)
    (amplitude : Fin N → Complex) (reference : Reference.Index) :
    ‖Stream.sourceExpansion ctx physicalWidth wires N fitted Reference amplitude reference‖ ^ 2 =
      ∑ row : Fin N, ‖amplitude row‖ ^ 2 := by
  let basis (row : Fin N) := EncodedPower.wordJointEmbedding ctx physicalWidth wires Reference
    ((0, Stream.canonicalWord physicalWidth N fitted row), reference)
  have distinct : Function.Injective basis := by
    intro left right equal
    have labels := (EncodedPower.wordJointEmbedding ctx physicalWidth wires Reference).injective
      equal
    apply Fin.ext
    exact congrArg (fun index : (Fin 2 × Fin (2 ^ physicalWidth)) × Reference.Index =>
      index.1.2.val) labels
  have norm := HilbertVector.norm_sum_smul_ket_eq_sqrt_sum_norm_sq
    Finset.univ basis distinct amplitude
  change ‖Stream.sourceExpansion ctx physicalWidth wires N fitted Reference amplitude
    reference‖ = _ at norm
  rw [norm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
