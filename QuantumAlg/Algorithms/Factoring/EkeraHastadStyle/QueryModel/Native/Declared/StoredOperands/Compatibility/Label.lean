/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Quantum.Query.Word
import Mathlib.Data.Nat.GCD.Basic

/-! # The original total generator and target from two actual canonical words -/

namespace QuantumAlg.OracleModel.WordQuery

noncomputable section

/-- Total unit selected by a raw unsigned value in the original declared stage. -/
def rawUnit (modulus raw : Nat) : (ZMod modulus)ˣ :=
  if coprime : Nat.Coprime raw modulus then ZMod.unitOfCoprime raw coprime else 1

private lemma coprime_of_mod_coprime (modulus raw : Nat)
    (same : Nat.Coprime (raw % modulus) modulus) : Nat.Coprime raw modulus := by
  change Nat.gcd (raw % modulus) modulus = 1 at same
  change Nat.gcd raw modulus = 1
  exact (Nat.gcd_comm raw modulus).trans ((Nat.gcd_rec modulus raw).trans same)

/-- Canonical reduction followed by the actual closed decoder preserves the total unit. -/
lemma residueUnit_mod_eq (modulus raw : Nat) [NeZero modulus] :
    residueUnit modulus (raw % modulus) = rawUnit modulus raw := by
  classical
  by_cases valid : Nat.Coprime raw modulus
  · rw [rawUnit, dite_eq_left valid]
    apply residueUnit_eq
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
  · rw [rawUnit, dite_eq_right valid]
    refine residueUnit_fallback modulus (raw % modulus) ?_
    intro represented
    obtain ⟨unit, value⟩ := represented
    have canonical : Nat.Coprime (raw % modulus) modulus := by
      rw [← value]
      exact ZMod.val_coe_unit_coprime unit
    exact valid (coprime_of_mod_coprime modulus raw canonical)

private lemma rawUnit_pow (modulus raw exponent : Nat) :
    rawUnit modulus (raw ^ exponent) = rawUnit modulus raw ^ exponent := by
  classical
  unfold rawUnit
  by_cases valid : Nat.Coprime raw modulus
  · rw [dite_eq_left (valid.pow_left exponent), dite_eq_left valid]
    apply Units.ext
    simp only [ZMod.coe_unitOfCoprime, Units.val_pow_eq_pow_val, Nat.cast_pow]
  · rw [dite_eq_right valid, one_pow]
    cases exponent with
    | zero =>
        rw [pow_zero, dite_eq_left (by simp : Nat.Coprime 1 modulus)]
        apply Units.ext
        simp only [ZMod.coe_unitOfCoprime, Units.val_one, Nat.cast_one]
    | succ exponent =>
        rw [dite_eq_right (fun validPower => valid
          ((Nat.coprime_pow_left_iff (Nat.succ_pos exponent) raw modulus).mp validPower))]

variable {model : OracleModel} {ctx : RuntimeCtx .quantum} {arity : Nat}

/-- Canonical generator and paid modular power decode to both original total labels. -/
lemma residuePair_label_mod_power {modulus width : Nat} [NeZero modulus]
    (query : WordQuery model ctx (width + width) arity)
    {queryType : model.Query = ((ZMod modulus)ˣ × (ZMod modulus)ˣ)}
    {coordinate : model.Coordinate}
    {uniform : ∀ token, model.coordinate token = coordinate}
    {first second : CInputRef ctx (.unsignedWord width)}
    (sourceEq : query.source = .residuePair queryType coordinate uniform first second)
    (left right : Fin (2 ^ width)) (raw exponent : Nat)
    (leftEq : left.val = raw % modulus) (rightEq : right.val = raw ^ exponent % modulus) :
    cast queryType (query.label (residuePairWordEquiv width (left, right))) =
      (rawUnit modulus raw, rawUnit modulus raw ^ exponent) := by
  rw [label, sourceEq]
  simp only [sourceLabel, Equiv.symm_apply_apply, cast_cast, cast_eq, leftEq, rightEq]
  exact Prod.ext (residueUnit_mod_eq modulus raw)
    ((residueUnit_mod_eq modulus (raw ^ exponent)).trans (rawUnit_pow modulus raw exponent))

end

end QuantumAlg.OracleModel.WordQuery
