/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.CoherentAction
import Mathlib.Tactic.Ring

/-!
# The exact complex joint kernel of the actual member

The paid inverse consumes the actual first return. Its complete outer
Store is the first chronological write sequence, and its inverse is the
unit prescribed by the original target read.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member

noncomputable section

open Execution Execution.Instrument
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators

private lemma compose_scaled_kernels {ctx : RuntimeCtx .quantum} {width N : Nat}
    (wires : (Physical.qubits width).toQuantum.wires = ctx.quantumLayout.wires)
    (fitted : N ≤ 2 ^ width) (head tail : HilbertOperator ctx.register)
    (headScalar tailScalar : ℂ) (firstKernel secondKernel : Matrix (Fin N) (Fin N) ℂ)
    (Reference : Register) (source : Fin N) (reference : Reference.Index)
    (headAction : (referenceLift Reference head).applyVec
      (EncodedPower.wordKet ctx width wires Reference 0
        (Stream.canonicalWord width N fitted source) reference) =
      headScalar • Stream.sourceExpansion ctx width wires N fitted Reference
        (fun target => firstKernel target source) reference)
    (tailAction : ∀ input : Fin N, (referenceLift Reference tail).applyVec
      (EncodedPower.wordKet ctx width wires Reference 0
        (Stream.canonicalWord width N fitted input) reference) =
      tailScalar • Stream.sourceExpansion ctx width wires N fitted Reference
        (fun target => secondKernel target input) reference) :
    (referenceLift Reference (tail * head)).applyVec
        (EncodedPower.wordKet ctx width wires Reference 0
          (Stream.canonicalWord width N fitted source) reference) =
      (headScalar * tailScalar) • Stream.sourceExpansion ctx width wires N fitted Reference
        (fun target => (secondKernel * firstKernel) target source) reference := by
  rw [referenceLift_mul, HilbertOperator.mul_applyVec, headAction]
  simp only [Stream.sourceExpansion, HilbertOperator.applyVec_smul, HilbertOperator.applyVec_sum,
    tailAction, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro target _
  apply Finset.sum_congr rfl
  intro between _
  exact congrArg (fun scalar : ℂ => scalar • _) (by ring)

private lemma inverse_value_of_reads {liveModulus liveTarget N target capacity result : Nat}
    (sameModulus : liveModulus = N) (sameTarget : liveTarget = target)
    (positive : 0 < N) (fitted : N ≤ capacity) (coprime : Nat.Coprime target N)
    (computed : 0 < liveModulus → liveModulus ≤ capacity →
      ∀ h : Nat.Coprime liveTarget liveModulus,
        result =
          (((ModularMultiplication.unitOfCoprime h)⁻¹ : (ZMod liveModulus)ˣ) :
            ZMod liveModulus).val) :
    result = (((ModularMultiplication.unitOfCoprime coprime)⁻¹ : (ZMod N)ˣ) : ZMod N).val := by
  subst liveModulus
  subst liveTarget
  exact computed positive fitted coprime

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  (before : Store (KernelCtx caller noQuantum m ell width) × model.HiddenState)

private lemma paid_second_input_values (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (modulusValue : (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N)
    (coprime : Nat.Coprime
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat N)
    (left : (firstStream caller noQuantum m ell width generator modulus environment).1) :
    let live := secondInput caller noQuantum m ell width generator target modulus environment
      before left
    (live.1.read (secondModulus caller noQuantum m ell width modulus)).toNat = N ∧
      (live.1.read (secondBase caller noQuantum m ell width)).toNat =
        (((ModularMultiplication.unitOfCoprime coprime)⁻¹ : (ZMod N)ˣ) : ZMod N).val := by
  let first := firstStream caller noQuantum m ell width generator modulus environment
  let : Fintype first.1 := first.2.1
  let middle := (first.2.2.record before left).1
  let entered := (Inputs.entered (width := width + 1) middle.1, middle.2)
  have enteredRead {shape : CShape} (ref : CInputRef caller shape) :
      entered.1.read (Inputs.input (Stream.input caller noQuantum m ell (width + 1) ref)) =
        before.1.read (Stream.input caller noQuantum m ell (width + 1) ref) :=
    (Inputs.input_entered (width := width + 1) middle.1
      (Stream.input caller noQuantum m ell (width + 1) ref)).trans
      (Stream.program_read caller noQuantum m ell (width + 1) generator modulus
        environment ref before left)
  have readModulus := (congrArg CShape.Value.toNat (enteredRead modulus)).trans modulusValue
  have readTarget := congrArg CShape.Value.toNat (enteredRead target)
  have modEq := inverseActual_modulus caller noQuantum m ell (width + 1) target modulus
    environment entered
  let produced := (inverseActual caller noQuantum m ell (width + 1) target modulus
    environment).record entered ()
  let value := (produced.1.1.read (inverseRead caller noQuantum m ell (width + 1))).toNat
  have liveValue :
      ((secondInput caller noQuantum m ell width generator target modulus environment
        before left).1.read (secondBase caller noQuantum m ell width)).toNat = value := rfl
  refine ⟨(congrArg CShape.Value.toNat modEq).trans readModulus, liveValue.trans ?_⟩
  exact inverse_value_of_reads (result := value) readModulus readTarget positive fitted coprime
    (fun nonzero bound unit =>
      (inverseActual_value caller noQuantum m ell (width + 1) target modulus environment
        entered nonzero bound unit).2)

/-- Every canonical column factors on the whole actual outcome, including zero labels. -/
lemma joint_scalar_action (N : Nat) (positive : 0 < N) (fitted : N ≤ 2 ^ (width + 1))
    (unit : (ZMod N)ˣ)
    (modulusValue : (before.1.read (firstModulus caller noQuantum m ell width modulus)).toNat = N)
    (baseValue : (before.1.read (firstBase caller noQuantum m ell width generator)).toNat =
      (unit : ZMod N).val)
    (coprime : Nat.Coprime
      (before.1.read (Stream.input caller noQuantum m ell (width + 1) target)).toNat N) :
    let ctx := KernelCtx caller noQuantum m ell width
    let wires := context_wires caller noQuantum m ell (width + 1)
    let chosen := actual caller noQuantum m ell (width + 1) generator target modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ outcome (Reference : Register) (source : Fin N) (reference : Reference.Index),
      (referenceLift Reference (chosen.2.2.operator before outcome)).applyVec
          (EncodedPower.wordKet ctx (width + 1) wires Reference 0
            (Stream.canonicalWord (width + 1) N fitted source) reference) =
        jointAmplitude caller noQuantum m ell width generator target modulus environment
            before outcome •
          Stream.sourceExpansion ctx (width + 1) wires N fitted Reference
            (fun result => jointTaggedKernel caller noQuantum m ell (width + 1) N positive
              unit (ModularMultiplication.unitOfCoprime coprime)⁻¹ before.1
              (jointTags caller noQuantum m ell (width + 1) generator target modulus environment
                outcome) result source) reference := by
  dsimp only
  rintro ⟨left, ⟨⟨⟩, right⟩⟩ Reference source reference
  let ctx := KernelCtx caller noQuantum m ell width
  let wires := context_wires caller noQuantum m ell (width + 1)
  let first := firstStream caller noQuantum m ell width generator modulus environment
  let stream := secondStreamActual caller noQuantum m ell (width + 1) modulus environment
  let : Fintype first.1 := first.2.1
  let : Fintype stream.1 := stream.2.1
  let middle := (first.2.2.record before left).1
  let produced := secondInput caller noQuantum m ell width generator target modulus environment
    before left
  let inverseUnit := (ModularMultiplication.unitOfCoprime coprime)⁻¹
  have paid := paid_second_input_values caller noQuantum m ell width generator target modulus
    environment before N positive fitted modulusValue coprime left
  have leftAction := first_suffix_scalar_action caller noQuantum m ell width generator modulus
    environment N positive fitted unit (ell + m) 0 (by omega) before left
    modulusValue baseValue Reference source reference
  have rightAction := second_suffix_scalar_action caller noQuantum m ell width modulus environment
    N positive fitted inverseUnit ell 0 (by simp) produced right paid.1 paid.2
  have projected : scopedProjection caller noQuantum m ell (width + 1) produced.1 = middle.1 :=
    inverse_produced_projection caller noQuantum m ell width target modulus environment middle
  have writes := first_suffix_store caller noQuantum m ell (width + 1) generator modulus
    environment (ell + m) 0 (by omega) before left
  rw [projected, show middle.1 = _ from writes] at rightAction
  rw [actual_operator caller noQuantum m ell (width + 1) generator target modulus environment
    before left ((), right)]
  rw [secondActual_operator caller noQuantum m ell (width + 1) target modulus environment
    middle right]
  exact compose_scaled_kernels (ctx := ctx) wires fitted _ _ _ _ _ _ Reference source reference
    leftAction (fun input => rightAction Reference input reference)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member
