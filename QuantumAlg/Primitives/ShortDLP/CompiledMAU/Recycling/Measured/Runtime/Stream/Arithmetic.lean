/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream.Execution
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stage.Arithmetic

/-! # Canonical data for the actual chronological paid stream

The finite kernel follows the true returned Store and actual measurement tags. Units interpret
actual input reads; no unit, inverse, action or domain certificate selects the constructor.
The full Nat modulus retains N=1, even and full-capacity inputs [GN96, 9511007.tex:214-266].
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
noncomputable section
open Execution Execution.Instrument EncodedBit EncodedBit.MeasuredUncompute
open MAU.Addition.Gidney.Measured.Instruction
open ShortDLP.CompiledMAU.Recycling ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured MAU.Multiplication.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators
attribute [local instance] Classical.decEq
variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
/-- The canonical finite source is placed in the original word without truncating its modulus. -/
def canonicalWord (width N : Nat) (fitted : N ≤ 2 ^ width) (source : Fin N) : Fin (2 ^ width) :=
  ⟨source.val, lt_of_lt_of_le source.isLt fitted⟩
/-- A mathematical source image interprets the genuine unit read; it never selects code. -/
def movedSource (N : Nat) (positive : 0 < N) (unit : (ZMod N)ˣ) (index : Nat)
    (bit : Fin 2) (source : Fin N) : Fin N :=
  if finTwoEquiv bit then
    ⟨(((unit ^ (2 ^ index : Nat) : (ZMod N)ˣ) : ZMod N).val * source.val) % N,
      Nat.mod_lt _ positive⟩
  else source
/-- Both physical H branches remain canonical, including N=1 and full-capacity moduli. -/
lemma imageIndex_canonical (width N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width)
    (unit : (ZMod N)ˣ) (index : Nat) (bit : Fin 2) (source : Fin N) :
    (EncodedPower.imageIndex width N positive fitted unit index bit
      (canonicalWord width N fitted source)).2 =
      canonicalWord width N fitted (movedSource N positive unit index bit source) := by
  apply Fin.ext
  change (EncodedPower.imageWord width N positive fitted unit index (finTwoEquiv bit)
    (BitVec.ofFin (canonicalWord width N fitted source))).toNat = _
  rw [EncodedPower.imageWord_value]
  simp only [BitVec.toNat_ofFin, canonicalWord, Fin.val_mk]
  unfold movedSource
  split_ifs <;> rfl
/-- The true H/feedback/H/MZ coefficient retains the chronological Power scalar. -/
def stageCoefficient (power feedback : Complex) (measured bit : Fin 2) : Complex :=
  (Gate.HOp bit 0 * power) *
    ((if bit = 0 then 1 else feedback) *
      (NormalizedVector.invSqrt2 * character measured (finTwoEquiv bit)))
/-- An independent canonical output vector contains only mathematical source data and scalars. -/
def stageCanonicalVector (ctx : RuntimeCtx .quantum) (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ) (index : Nat)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (coefficient : Fin 2 → Complex) : HilbertVector (ctx.register.prod Reference) :=
  ∑ bit : Fin 2, coefficient bit • EncodedPower.wordKet ctx width sameWires Reference 0
    (canonicalWord width N fitted (movedSource N positive unit index bit source)) reference
/-- Actual data reads the paid scalar, current feedback and genuine MZ tag from this Stage. -/
def stageCoefficientAt
    (base : CInputRef (Ctx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Ctx caller noQuantum m ell (width + 1))
      (.unsignedWord (width + 2))) (position : Fin (ell + m))
    (environment : model.Environment)
    (original : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState)
    (outcome : (Stage.actual caller noQuantum m ell (width + 1) true
      (firstCell caller noQuantum m ell (width + 1))
      base
      modulus position environment).1) :
    Fin 2 → Complex :=
  stageCoefficient
    (EncodedPower.powerScalar (Ctx caller noQuantum m ell (width + 1)) width
      base
      modulus position.rev.val environment original)
    (feedbackScalar caller noQuantum m ell (width + 1) true
      (firstCell caller noQuantum m ell (width + 1)) position position.val le_rfl original.1)
    (Stage.measuredOutcome caller noQuantum m ell (width + 1) true
      (firstCell caller noQuantum m ell (width + 1))
      base
      modulus position environment outcome)
/-- A finite coherent canonical expansion is pure physical source data beside any reference. -/
def sourceExpansion (ctx : RuntimeCtx .quantum) (width : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (N : Nat) (fitted : N ≤ 2 ^ width) (Reference : Register)
    (coefficient : Fin N → Complex) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  ∑ source, coefficient source • EncodedPower.wordKet ctx width sameWires Reference 0
    (canonicalWord width N fitted source) reference
/-- This data value is exactly the existing actual Stage on the original lifted references. -/
private def stageRecord (base : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (position : Fin (ell + m))
    (environment : model.Environment) :=
  Stage.actual caller noQuantum m ell (width + 1) true
    (firstCell caller noQuantum m ell (width + 1))
    (input caller noQuantum m ell (width + 1) base)
    (input caller noQuantum m ell (width + 1) modulus) position environment
private lemma product_zero {R : Register} (left right : HilbertOperator R)
    (zero : left = 0 ∨ right = 0) : left * right = 0 := by
  rcases zero with zero | zero <;> simp only [zero, zero_mul, mul_zero]
/-- The data kernel uses actual tags, returned Stores and paid Power scalars. -/
def suffixKernel (base : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (N : Nat) (positive : 0 < N) (unit : (ZMod N)ˣ) :
    (remaining position : Nat) → (bounded : position + remaining ≤ ell + m) →
      (original : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState) →
      (suffixActual caller noQuantum m ell (width + 1) base modulus environment
        remaining position bounded).1 → Matrix (Fin N) (Fin N) Complex
  | 0, _, _, _, _ => 1
  | remaining + 1, position, bounded, original, outcome =>
      let current : Fin (ell + m) := ⟨position, by omega⟩
      let head := stageRecord caller noQuantum m ell width base modulus current environment
      letI : Fintype head.1 := head.2.1
      let next := suffixKernel base modulus environment N positive unit remaining (position + 1)
        (by omega) (head.2.2.record original outcome.1).1 outcome.2
      fun target source => ∑ bit : Fin 2,
        stageCoefficientAt caller noQuantum m ell width
          (input caller noQuantum m ell (width + 1) base)
          (input caller noQuantum m ell (width + 1) modulus) current environment
          original outcome.1 bit *
        next target (movedSource N positive unit current.rev.val bit source)
/-- The identity kernel retains the original canonical word and the complete reference. -/
lemma sourceExpansion_identity (ctx : RuntimeCtx .quantum) (width N : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (fitted : N ≤ 2 ^ width) (Reference : Register) (source : Fin N)
    (reference : Reference.Index) :
    sourceExpansion ctx width sameWires N fitted Reference (fun target =>
      (1 : Matrix (Fin N) (Fin N) Complex) target source) reference =
      EncodedPower.wordKet ctx width sameWires Reference 0
        (canonicalWord width N fitted source) reference := by
  simp [sourceExpansion, Matrix.one_apply]
/-- Pure finite source expansions distribute the two actual physical branch coefficients. -/
lemma expansion_compose {R : Register} {N : Nat} (output : Fin N → HilbertVector R)
    (coefficient : Fin 2 → Complex) (kernel : Matrix (Fin N) (Fin N) Complex)
    (source : Fin 2 → Fin N) :
    (∑ bit : Fin 2, coefficient bit •
      (∑ target : Fin N, kernel target (source bit) • output target)) =
    ∑ target : Fin N, (∑ bit : Fin 2, coefficient bit * kernel target (source bit)) •
      output target := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
/-- The accepted Stage data has exactly the two canonical physical source images. -/
lemma stageImage_canonical (ctx : RuntimeCtx .quantum) (width N : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ) (index : Nat)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (power feedback : Complex) (measured : Fin 2) :
    Stage.stageImageVector ctx width sameWires Reference N positive fitted unit index 0
      (canonicalWord width N fitted source) reference power feedback measured =
    ∑ bit : Fin 2, stageCoefficient power feedback measured bit •
      EncodedPower.wordKet ctx width sameWires Reference 0
        (canonicalWord width N fitted (movedSource N positive unit index bit source))
          reference := by
  apply Finset.sum_congr rfl
  intro bit _
  apply congrArg (fun word : Fin (2 ^ width) => stageCoefficient power feedback measured bit •
    EncodedPower.wordKet ctx width sameWires Reference 0 word reference)
  exact imageIndex_canonical width N positive fitted unit index bit source
/-- Read transport is pure data and never repeatedly reduces an actual Store inside ZMod. -/
lemma stageImage_transport (ctx : RuntimeCtx .quantum) (width actual N : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (same : actual = N) (positiveActual : 0 < actual) (fittedActual : actual ≤ 2 ^ width)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ) (index : Nat)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (power feedback : Complex) (measured : Fin 2) :
    Stage.stageImageVector ctx width sameWires Reference actual positiveActual fittedActual
      (Prepared.unitAtRead same unit) index 0 (canonicalWord width N fitted source) reference
      power feedback measured =
    ∑ bit : Fin 2, stageCoefficient power feedback measured bit •
      EncodedPower.wordKet ctx width sameWires Reference 0
        (canonicalWord width N fitted (movedSource N positive unit index bit source))
          reference := by
  subst actual
  exact stageImage_canonical ctx width N sameWires positive fitted unit index
    Reference source reference power feedback measured
/-- A genuine Stage interprets named actual reads and expands its full reference action. -/
lemma stage_named_action
    (base : CInputRef (Ctx caller noQuantum m ell (width + 1)) (.unsignedWord (width + 1)))
    (modulus : CInputRef (Ctx caller noQuantum m ell (width + 1))
      (.unsignedWord (width + 2))) (position : Fin (ell + m))
    (environment : model.Environment)
    (original : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState)
    (N : Nat) (same : (original.1.read
      modulus).toNat = N)
    (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (baseValue : (original.1.read base).toNat =
      (unit : ZMod N).val) :
    let chosen := Stage.actual caller noQuantum m ell (width + 1) true
      (firstCell caller noQuantum m ell (width + 1))
      base
      modulus position environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      HilbertOperator.applyVec
        (R := (Ctx caller noQuantum m ell (width + 1)).register.prod Reference)
        (referenceLift (Local := (Ctx caller noQuantum m ell (width + 1)).register)
          Reference (chosen.2.2.operator original outcome))
        (EncodedPower.wordKet (Ctx caller noQuantum m ell (width + 1)) (width + 1)
          (context_wires caller noQuantum m ell (width + 1)) Reference 0
            (canonicalWord (width + 1) N fitted source) reference) =
      stageCanonicalVector (Ctx caller noQuantum m ell (width + 1)) (width + 1)
        (context_wires caller noQuantum m ell (width + 1)) N positive fitted unit position.rev.val
        Reference source reference
        (stageCoefficientAt caller noQuantum m ell width base modulus position environment
          original outcome) := by
  intro chosen finite outcome
  have positiveActual := lt_of_lt_of_eq positive same.symm
  have fittedActual := same.trans_le fitted
  have actualBase := baseValue.trans (Prepared.unitAtRead_value same unit).symm
  have action := Stage.stage_word_image caller noQuantum m ell width true
    (firstCell caller noQuantum m ell (width + 1))
    base
    modulus position environment original
    positiveActual fittedActual (Prepared.unitAtRead same unit) actualBase outcome
  rcases action with zero | acted
  · exact Or.inl zero
  · right
    intro Reference source reference
    have canonical := lt_of_lt_of_eq source.isLt same.symm
    exact (acted Reference 0 (canonicalWord (width + 1) N fitted source) reference canonical).trans
      (stageImage_transport (Ctx caller noQuantum m ell (width + 1)) (width + 1) _ N
        (context_wires caller noQuantum m ell (width + 1)) same positiveActual fittedActual
        positive fitted unit position.rev.val Reference source reference _ _ _)
/-- Composition acts on a fixed family of physical kets with arbitrary reference indices. -/
private lemma reference_composition {Local : Register} {N : Nat}
    (ket : (Reference : Register) → Fin N → Reference.Index →
      HilbertVector (Local.prod Reference))
    (move : Fin 2 → Fin N → Fin N)
    (head tail : HilbertOperator Local) (coefficient : Fin 2 → Complex)
    (kernel : Matrix (Fin N) (Fin N) Complex)
    (first : head = 0 ∨ ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference head).applyVec (ket Reference source reference) =
        ∑ bit : Fin 2, coefficient bit • ket Reference (move bit source) reference)
    (last : tail = 0 ∨ ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference tail).applyVec (ket Reference source reference) =
        ∑ target : Fin N, kernel target source • ket Reference target reference) :
    tail * head = 0 ∨ ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference (tail * head)).applyVec (ket Reference source reference) =
        ∑ target : Fin N,
          (∑ bit : Fin 2, coefficient bit * kernel target (move bit source)) •
            ket Reference target reference := by
  rcases first with zero | first
  · exact Or.inl (product_zero _ _ (Or.inr zero))
  rcases last with zero | last
  · exact Or.inl (product_zero _ _ (Or.inl zero))
  right
  intro Reference source reference
  rw [referenceLift_mul, HilbertOperator.mul_applyVec, first Reference source reference,
    HilbertOperator.applyVec_sum]
  calc
    _ = ∑ bit : Fin 2, coefficient bit •
        (∑ target : Fin N, kernel target (move bit source) • ket Reference target reference) := by
      apply Finset.sum_congr rfl
      intro bit _
      rw [HilbertOperator.applyVec_smul, last Reference (move bit source) reference]
    _ = _ := expansion_compose (fun target => ket Reference target reference)
      coefficient kernel (fun bit => move bit source)

/-- Independent linear algebra composes the two canonical physical source actions. -/
private lemma canonical_composition (ctx : RuntimeCtx .quantum) (width N : Nat)
    (sameWires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (positive : 0 < N) (fitted : N ≤ 2 ^ width) (unit : (ZMod N)ˣ) (index : Nat)
    (head tail : HilbertOperator ctx.register) (coefficient : Fin 2 → Complex)
    (kernel : Matrix (Fin N) (Fin N) Complex)
    (first : head = 0 ∨ ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference head).applyVec (EncodedPower.wordKet ctx width sameWires Reference
        0 (canonicalWord width N fitted source) reference) =
      stageCanonicalVector ctx width sameWires N positive fitted unit index Reference source
        reference coefficient)
    (last : tail = 0 ∨ ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference tail).applyVec (EncodedPower.wordKet ctx width sameWires Reference
        0 (canonicalWord width N fitted source) reference) =
      sourceExpansion ctx width sameWires N fitted Reference (fun target => kernel target source)
        reference) :
    tail * head = 0 ∨ ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference (tail * head)).applyVec (EncodedPower.wordKet ctx width sameWires
        Reference 0 (canonicalWord width N fitted source) reference) =
      sourceExpansion ctx width sameWires N fitted Reference (fun target =>
        ∑ bit : Fin 2, coefficient bit * kernel target
          (movedSource N positive unit index bit source)) reference := by
  unfold stageCanonicalVector at first
  unfold sourceExpansion at last ⊢
  exact reference_composition
    (fun Reference source reference => EncodedPower.wordKet ctx width sameWires Reference 0
      (canonicalWord width N fitted source) reference)
    (movedSource N positive unit index) head tail coefficient kernel first last

/-- Complete actual suffix action uses its explicit chronological coefficient kernel. -/
lemma suffix_action (base : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (remaining : Nat) : ∀ position (bounded : position + remaining ≤ ell + m),
    let actualBase := input caller noQuantum m ell (width + 1) base
    let actualModulus := input caller noQuantum m ell (width + 1) modulus
    let chosen := suffixActual caller noQuantum m ell (width + 1) base modulus environment
      remaining position bounded
    let : Fintype chosen.1 := chosen.2.1
    ∀ original,
      (original.1.read actualModulus).toNat = N →
      (original.1.read actualBase).toNat =
        (unit : ZMod N).val →
      ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (source : Fin N) (reference : Reference.Index),
        (referenceLift Reference (chosen.2.2.operator original outcome)).applyVec
          (EncodedPower.wordKet (Ctx caller noQuantum m ell (width + 1)) (width + 1)
            (context_wires caller noQuantum m ell (width + 1)) Reference 0
              (canonicalWord (width + 1) N fitted source) reference) =
        sourceExpansion (Ctx caller noQuantum m ell (width + 1)) (width + 1)
          (context_wires caller noQuantum m ell (width + 1)) N fitted Reference
          (fun target => suffixKernel caller noQuantum m ell width base modulus environment
            N positive unit remaining position bounded original outcome target source)
          reference := by
  induction remaining with
  | zero =>
      intro position bounded actualBase actualModulus chosen finite original same baseValue outcome
      right
      intro Reference source reference
      change (referenceLift Reference (1 : HilbertOperator
        (Ctx caller noQuantum m ell (width + 1)).register)).applyVec _ = _
      rw [Scope.lift_one, HilbertOperator.one_applyVec]
      exact (sourceExpansion_identity _ _ _ _ fitted Reference source reference).symm
  | succ remaining ih =>
      intro position bounded actualBase actualModulus chosen finite original same baseValue outcome
      let current : Fin (ell + m) := ⟨position, by omega⟩
      let head := stageRecord caller noQuantum m ell width base modulus current environment
      let tail := suffixActual caller noQuantum m ell (width + 1) base modulus environment
        remaining (position + 1) (by omega)
      let : Fintype head.1 := head.2.1
      let : Fintype tail.1 := tail.2.1
      have first := stage_named_action caller noQuantum m ell width actualBase actualModulus current
        environment original N same positive fitted unit baseValue outcome.1
      have nextMod := (congrArg CShape.Value.toNat
        (stage_read caller noQuantum m ell (width + 1) base modulus current environment
          modulus original outcome.1)).trans same
      have nextBase := (congrArg CShape.Value.toNat
        (stage_read caller noQuantum m ell (width + 1) base modulus current environment
          base original outcome.1)).trans baseValue
      have last := ih (position + 1) (by omega) (head.2.2.record original outcome.1).1
        nextMod nextBase outcome.2
      exact canonical_composition (Ctx caller noQuantum m ell (width + 1)) (width + 1) N
        (context_wires caller noQuantum m ell (width + 1)) positive fitted unit current.rev.val
        (head.2.2.operator original outcome.1)
        (tail.2.2.operator (head.2.2.record original outcome.1).1 outcome.2)
        (stageCoefficientAt caller noQuantum m ell width actualBase actualModulus current
          environment original outcome.1)
        (suffixKernel caller noQuantum m ell width base modulus environment N positive unit
          remaining (position + 1) (by omega) (head.2.2.record original outcome.1).1 outcome.2)
        first last
/-- The whole stream internally instantiates its original actual modulus read. -/
lemma actual_action (base : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (original : Store (Ctx caller noQuantum m ell (width + 1)) × model.HiddenState)
    (positive : 0 < (original.1.read (input caller noQuantum m ell (width + 1) modulus)).toNat)
    (fitted : (original.1.read (input caller noQuantum m ell (width + 1) modulus)).toNat ≤
      2 ^ (width + 1))
    (unit : (ZMod (original.1.read (input caller noQuantum m ell (width + 1) modulus)).toNat)ˣ)
    (baseValue : (original.1.read (input caller noQuantum m ell (width + 1) base)).toNat =
      (unit : ZMod (original.1.read
        (input caller noQuantum m ell (width + 1) modulus)).toNat).val) :
    let chosen := actual caller noQuantum m ell (width + 1) base modulus environment
    let : Fintype chosen.1 := chosen.2.1
    ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register)
        (source : Fin (original.1.read (input caller noQuantum m ell (width + 1) modulus)).toNat)
        (reference : Reference.Index),
        (referenceLift Reference (chosen.2.2.operator original outcome)).applyVec
          (EncodedPower.wordKet (Ctx caller noQuantum m ell (width + 1)) (width + 1)
            (context_wires caller noQuantum m ell (width + 1)) Reference 0
            (canonicalWord (width + 1) _ fitted source) reference) =
        sourceExpansion (Ctx caller noQuantum m ell (width + 1)) (width + 1)
          (context_wires caller noQuantum m ell (width + 1)) _ fitted Reference
          (fun target => suffixKernel caller noQuantum m ell width base modulus environment
            _ positive unit (ell + m) 0 (by omega) original outcome target source) reference :=
  suffix_action caller noQuantum m ell width base modulus environment _ positive fitted unit
    (ell + m) 0 (by omega) original rfl baseValue
/-- Finite coherent source/reference amplitudes follow the same actual chronological kernel. -/
lemma suffix_expansion (base : CInputRef caller (.unsignedWord (width + 1)))
    (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
    (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1)) (unit : (ZMod N)ˣ)
    (remaining position : Nat) (bounded : position + remaining ≤ ell + m) :
    let chosen := suffixActual caller noQuantum m ell (width + 1) base modulus environment
      remaining position bounded
    let : Fintype chosen.1 := chosen.2.1
    ∀ original,
      (original.1.read (input caller noQuantum m ell (width + 1) modulus)).toNat = N →
      (original.1.read (input caller noQuantum m ell (width + 1) base)).toNat =
        (unit : ZMod N).val →
      ∀ outcome, chosen.2.2.operator original outcome = 0 ∨
      ∀ (Reference : Register) (coefficient : Fin N → Reference.Index → Complex),
        (referenceLift Reference (chosen.2.2.operator original outcome)).applyVec
          (∑ reference, sourceExpansion (Ctx caller noQuantum m ell (width + 1)) (width + 1)
            (context_wires caller noQuantum m ell (width + 1)) N fitted Reference
            (fun source => coefficient source reference) reference) =
        ∑ reference, ∑ source, coefficient source reference •
          sourceExpansion (Ctx caller noQuantum m ell (width + 1)) (width + 1)
            (context_wires caller noQuantum m ell (width + 1)) N fitted Reference
            (fun target => suffixKernel caller noQuantum m ell width base modulus environment
              N positive unit remaining position bounded original outcome target source)
              reference := by
  intro chosen finite original same baseValue outcome
  have action := suffix_action caller noQuantum m ell width base modulus environment
    N positive fitted unit remaining position bounded original same baseValue outcome
  rcases action with zero | acted
  · exact Or.inl zero
  · right
    intro Reference coefficient
    simp only [sourceExpansion, HilbertOperator.applyVec_sum, HilbertOperator.applyVec_smul]
    apply Finset.sum_congr rfl
    intro reference _
    apply Finset.sum_congr rfl
    intro source _
    exact congrArg (fun vector : HilbertVector
      ((Ctx caller noQuantum m ell (width + 1)).register.prod Reference) =>
        coefficient source reference • vector) (acted Reference source reference)

end
end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Stream
