/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.FiniteCyclicDLP.RawRecovery.Model
import all QuantumAlg.Util.FiniteCyclicDLP.SecretInput
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Correctness of candidate reconstruction from normalized Fourier residues -/

namespace QuantumAlg.FiniteCyclicDLP.Canonical.Probability

noncomputable section

universe u

variable {G : Type u} [Group G]

namespace RecoveryBridge

open ClassicalAlgorithms.Modular

/-- Modular negation of the normalized right frequency is exactly the
canonical representative of `secret * unit`. -/
lemma negateRight_normalized_val (P : KnownOrderProblem G)
    (input : SecretInput P) (unit : (ZMod P.order)ˣ)
    {width : Nat} (spec : ModulusSpec width) (hspec : spec.modulus = P.order)
    (normalized : ClassicalRoutines.FiniteCyclicDLP.RawRecovery.NormalizedInput spec)
    (hright : normalized.right.val = (-input.secret * (unit : ZMod P.order)).val) :
    (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight spec normalized).val =
      (input.secret * (unit : ZMod P.order)).val := by
  have hnegCast :
      ((spec.modulus - normalized.right.val : Nat) : ZMod P.order) =
        input.secret * (unit : ZMod P.order) := by
    let _ : NeZero P.order := ⟨P.order_ne_zero⟩
    have hrightLe : normalized.right.val ≤ spec.modulus :=
      normalized.right.isLt.le
    have hmodCast : (spec.modulus : ZMod P.order) = 0 := by
      rw [hspec]
      exact ZMod.natCast_self P.order
    have hrightCast :
        (normalized.right.val : ZMod P.order) =
          -input.secret * (unit : ZMod P.order) := by
      rw [hright, ZMod.natCast_zmod_val]
    rw [Nat.cast_sub hrightLe, hmodCast, hrightCast]
    ring
  unfold ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight
  change (spec.modulus - normalized.right.val) % spec.modulus = _
  have hval := congrArg ZMod.val hnegCast
  simpa [ZMod.val_natCast, hspec] using hval

/-- The fixed-width helper fed by the successful checked inverse returns the
advertised secret as its canonical candidate. -/
lemma helperOutput_normalized_candidate_val
    (P : KnownOrderProblem G) (input : SecretInput P)
    (unit : (ZMod P.order)ˣ)
    {width : Nat} (spec : ModulusSpec width) (hspec : spec.modulus = P.order)
    (normalized : ClassicalRoutines.FiniteCyclicDLP.RawRecovery.NormalizedInput spec)
    (hleft : normalized.left.val = (unit : ZMod P.order).val)
    (hright : normalized.right.val = (-input.secret * (unit : ZMod P.order)).val) :
    let inverse :=
      ClassicalAlgorithms.NumberTheory.inverseCandidate spec
        normalized.left
    (ClassicalRoutines.FiniteCyclicDLP.outputOf spec
      (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.helperInput spec
        normalized inverse)).candidate.val = input.secret.val := by
  let inverse :=
    ClassicalAlgorithms.NumberTheory.inverseCandidate spec
      normalized.left
  let _ : NeZero P.order := ⟨P.order_ne_zero⟩
  have hcoprime : Nat.Coprime normalized.left.val spec.modulus := by
    rw [hleft, hspec]
    exact ZMod.val_coe_unit_coprime unit
  have hnegated :
      (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight spec
        normalized).val = (input.secret * (unit : ZMod P.order)).val :=
    negateRight_normalized_val P input unit spec hspec normalized hright
  have hinverseLaw :
      normalized.left.val * inverse.val % spec.modulus = 1 :=
    ClassicalAlgorithms.NumberTheory.inverseCandidate_mul_mod
      spec normalized.left hcoprime
  have honeLt : 1 < P.order := by
    have : 2 ≤ P.order := hspec ▸ spec.two_le
    omega
  have hinverseCast :
      (unit : ZMod P.order) * (inverse.val : ZMod P.order) = 1 := by
    have hcast :
        ((normalized.left.val * inverse.val : Nat) : ZMod P.order) = 1 := by
      have hcast' := (ZMod.natCast_eq_natCast_iff'
        (normalized.left.val * inverse.val) 1 P.order).2 (by
          simpa [hspec, Nat.mod_eq_of_lt honeLt] using hinverseLaw)
      norm_num at hcast' ⊢
      exact hcast'
    rw [Nat.cast_mul, hleft, ZMod.natCast_zmod_val] at hcast
    exact hcast
  let candidate :=
    (ClassicalRoutines.FiniteCyclicDLP.outputOf spec
      (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.helperInput spec
        normalized inverse)).candidate
  have hcandidateCast : (candidate.val : ZMod P.order) = input.secret := by
    have hmodulus :
        (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight
            spec normalized).val * inverse.val % spec.modulus =
          (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight
            spec normalized).val * inverse.val % P.order :=
      congrArg
        (fun modulus =>
          (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight
              spec normalized).val * inverse.val % modulus)
        hspec
    change
      ((((ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight
        spec normalized).val * inverse.val) % spec.modulus : Nat) :
          ZMod P.order) = input.secret
    rw [hmodulus, ZMod.natCast_mod, Nat.cast_mul, hnegated,
      ZMod.natCast_zmod_val]
    calc
      input.secret * (unit : ZMod P.order) * (inverse.val : ZMod P.order) =
          input.secret *
            ((unit : ZMod P.order) * (inverse.val : ZMod P.order)) := by ring
      _ = input.secret := by rw [hinverseCast, mul_one]
  calc
    candidate.val = ((candidate.val : ZMod P.order)).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      exact candidate.isLt.trans_eq hspec
    _ = input.secret.val := congrArg ZMod.val hcandidateCast

/-- The independent reconstruction check accepts the recovered selected
candidate. -/
lemma helperOutput_normalized_verified
    (P : KnownOrderProblem G) (input : SecretInput P)
    (unit : (ZMod P.order)ˣ)
    {width : Nat} (spec : ModulusSpec width) (hspec : spec.modulus = P.order)
    (normalized : ClassicalRoutines.FiniteCyclicDLP.RawRecovery.NormalizedInput spec)
    (hleft : normalized.left.val = (unit : ZMod P.order).val)
    (hright : normalized.right.val = (-input.secret * (unit : ZMod P.order)).val) :
    let inverse :=
      ClassicalAlgorithms.NumberTheory.inverseCandidate spec
        normalized.left
    (ClassicalRoutines.FiniteCyclicDLP.outputOf spec
      (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.helperInput spec
        normalized inverse)).verified = true := by
  let inverse :=
    ClassicalAlgorithms.NumberTheory.inverseCandidate spec
      normalized.left
  let helper :=
    ClassicalRoutines.FiniteCyclicDLP.RawRecovery.helperInput spec
      normalized inverse
  have hcandidate :=
    helperOutput_normalized_candidate_val P input unit spec hspec normalized hleft hright
  have hnegated :
      (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight spec
        normalized).val = (input.secret * (unit : ZMod P.order)).val :=
    negateRight_normalized_val P input unit spec hspec normalized hright
  change decide
      (((ClassicalRoutines.FiniteCyclicDLP.recoverValue spec helper).val *
        helper.leftFrequency.val) % spec.modulus =
        helper.negatedRightFrequency.val) = true
  rw [decide_eq_true_eq]
  change
    ((ClassicalRoutines.FiniteCyclicDLP.outputOf spec helper).candidate.val *
        normalized.left.val) % spec.modulus =
      (ClassicalRoutines.FiniteCyclicDLP.RawRecovery.negateRight spec
        normalized).val
  rw [hcandidate, hleft, hnegated, hspec]
  exact (ZMod.val_mul input.secret (unit : ZMod P.order)).symm

end RecoveryBridge

end

end QuantumAlg.FiniteCyclicDLP.Canonical.Probability
