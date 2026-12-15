/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Suffix

/-!
# The actual signed sparse-complement correction
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg QuantumAlg.EncodedBit GateSpec

open Nat.FixedWidth.SignedPowers

/-- Translate only the target in the full joint frame. -/
def fixedTranslation (params : Parameters) (selected : Bool) (amount : Nat)
    (state : Registers params) : Registers params :=
  if selected then
    ((state.1.1, ⟨(state.1.2.val + amount) % capacity params,
      Nat.mod_lt _ (Nat.two_pow_pos (width params))⟩), state.2)
  else state

private lemma fixedTranslation_add (params : Parameters) (selected : Bool)
    (a b : Nat) (state : Registers params) :
    fixedTranslation params selected b (fixedTranslation params selected a state) =
      fixedTranslation params selected (a + b) state := by
  cases selected <;> simp only [fixedTranslation, Bool.false_eq_true, ↓reduceIte,
    Nat.mod_add_mod, Nat.add_assoc]

private lemma translate_list {α : Type} (params : Parameters) (digit : α → Term)
    (read : Registers params → Bool) (chunk : α → List (GateSpec (encoding params)))
    (ts : List α)
    (acts : ∀ t ∈ ts, ∀ x : Registers params,
      stepList (chunk t) x =
        fixedTranslation params (read x) (residue (width params) (digit t)) x ∧
      read (stepList (chunk t) x) = read x)
    (state : Registers params) :
    stepList (ts.flatMap chunk) state =
      fixedTranslation params (read state) ((ts.map digit).map (residue (width params))).sum
        state := by
  induction ts generalizing state with
  | nil =>
    have bound : state.1.2.val < capacity params := state.1.2.isLt
    simp [stepList, fixedTranslation, Nat.mod_eq_of_lt bound]
  | cons t ts ih =>
    obtain ⟨act, same⟩ := acts t List.mem_cons_self state
    rw [List.flatMap_cons, stepList_append,
      ih (fun u h => acts u (List.mem_cons_of_mem _ h)), same, act,
      List.map_cons, List.map_cons, List.sum_cons, fixedTranslation_add]

/-- A preserved control suffices for both a separate flag and a physically disjoint low bit. -/
lemma translate_terms {α : Type} (params : Parameters) (digit : α → Term)
    (read : Registers params → Bool) (chunk : α → List (GateSpec (encoding params)))
    {ts : List α} (normalized : ts.map digit = terms params)
    (acts : ∀ t ∈ ts, ∀ x : Registers params,
      stepList (chunk t) x =
        fixedTranslation params (read x) (residue (width params) (digit t)) x ∧
      read (stepList (chunk t) x) = read x)
    (state : Registers params) :
    stepList (ts.flatMap chunk) state =
      fixedTranslation params (read state) (complement params - 1) state := by
  obtain ⟨k, wraps⟩ := terms_residue params
  rw [translate_list params digit read chunk _ acts, normalized, wraps]
  simp only [fixedTranslation, ← Nat.add_assoc, Nat.add_mul_mod_self_right]

/-- Negative digits execute the literal inverse, including all dirty-wire repairs. -/
def signedSuffixGates (params : Parameters) (t : Term) : List (GateSpec (encoding params)) :=
  let forward := suffixIncrementGates params (width params - t.2) (Nat.sub_le _ _)
  if t.1 then forward else forward.reverse

/-- The leading increment and the canonical signed suffixes share the same control. -/
def sparseComplementGates (params : Parameters) : List (GateSpec (encoding params)) :=
  suffixIncrementGates params (width params) le_rfl ++
    (terms params).flatMap (signedSuffixGates params)

/-- The literal correction program allocates no additional word or flag. -/
def sparseComplementProgram (params : Parameters) : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (encoding params).width).toQuantum :=
  programList (QubitLayout.canonical _) .empty (sparseComplementGates params)

/-- Exact joint action in execution order. -/
def sparseComplementStep (params : Parameters) (state : Registers params) : Registers params :=
  stepList ((terms params).flatMap (signedSuffixGates params))
    (suffixIncrementStep params (width params) le_rfl state)

lemma sparseComplementGates_step (params : Parameters) (state : (Registers params)) :
    stepList (sparseComplementGates params) state = (sparseComplementStep params) state := by
  simp only [sparseComplementGates, stepList_append, suffixIncrementGates_step,
    sparseComplementStep]

/-- The same actual native instructions retain every amplitude and relative phase. -/
lemma sparseComplement_realizes (params : Parameters) (environment :
    OracleModel.empty.Interpretation) :
    UnitaryCircuit.Realizes (encoding params) (sparseComplementProgram params) environment
      (sparseComplementStep params) :=
  realizesList_congrStep (QubitLayout.canonical _) .empty (sparseComplementGates params)
    (sparseComplementGates_step params) environment

/-- Reversing the actual correction restores the complete original joint label. -/
lemma sparseComplement_reverse_restores (params : Parameters) (state : (Registers params)) :
    stepList (sparseComplementGates params).reverse ((sparseComplementStep params) state) = state
      := by
  rw [← sparseComplementGates_step]
  exact stepList_reverse_stepList (sparseComplementGates params) state

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
