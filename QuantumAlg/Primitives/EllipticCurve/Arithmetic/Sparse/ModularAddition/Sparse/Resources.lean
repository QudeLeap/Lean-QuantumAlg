/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Program

/-!
# Native event counts for signed word translations

Each digit uses the borrowed increment at its actual suffix length. Relocating
the control and reversing the instruction order both preserve every count.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition

noncomputable section

open QuantumAlg.EncodedBit GateSpec Nat.FixedWidth.SignedPowers

/-- Exact Toffolis, including empty and one-bit suffixes. -/
def suffixNativeToffolis (length : Nat) : Nat :=
  2 * length + 20 * (length - 1) + 4 * (length - 2)

def termsToffolis (params : Parameters) : Nat :=
  ((terms params).map fun t => suffixNativeToffolis (width params - t.2)).sum

def termsCNOTs (params : Parameters) : Nat :=
  ((terms params).map fun t => 2 * (width params - t.2)).sum

def termsCount (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) : Nat :=
  ((terms params).map fun t => ResourcePool.count focus
    (MAU.Addition.HRS.controlledBorrowedIncrementProgram (width params - t.2)).eventCost).sum

lemma termsCount_toffoli (params : Parameters) :
    termsCount params (.gate .toffoli) = termsToffolis params := by
  simp only [termsCount, MAU.Addition.HRS.hrsControlledBorrowedIncrement_toffoli_count,
    termsToffolis, suffixNativeToffolis]

lemma termsCount_cnot (params : Parameters) :
    termsCount params (.gate .cnot) = termsCNOTs params := by
  simp only [termsCount, MAU.Addition.HRS.hrsControlledBorrowedIncrement_cnot_count,
    termsCNOTs]

lemma termsCount_x (params : Parameters) :
    termsCount params (.gate .singleQubit) = 0 := by
  simp [termsCount, MAU.Addition.HRS.hrsControlledBorrowedIncrement_x_count]

/-- The typed list permits a proof of low-bit separation without a runtime branch. -/
lemma count_signed_terms {α : Type} (params : Parameters) (digit : α → Term)
    (chunk : α → List (GateSpec (encoding params))) {ts : List α}
    (normalized : ts.map digit = terms params)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty))
    (localCount : ∀ t, ((chunk t).map (event .empty)).count focus =
      ((MAU.Addition.HRS.controlledBorrowedIncrementGates
        (width params - (digit t).2)).map (event .empty)).count focus) :
    ((ts.flatMap chunk).map (event .empty)).count focus = termsCount params focus := by
  rw [termsCount, ← normalized]
  clear normalized
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.flatMap_cons, List.map_append, List.count_append, localCount, ih,
      List.map_cons, List.map_cons, List.sum_cons,
      MAU.Addition.HRS.controlledBorrowedIncrementProgram, programList_eventCost,
      ResourcePool.count_ofList]

lemma signedSuffix_count (params : Parameters)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    (((terms params).flatMap (signedSuffixGates params)).map (event .empty)).count focus =
      termsCount params focus := by
  refine count_signed_terms params id _ (List.map_id _) focus ?_
  intro t
  cases flag : t.1 <;> simp only [signedSuffixGates, flag, Bool.false_eq_true, ↓reduceIte,
    List.map_reverse, List.count_reverse, suffixIncrement_events, id_eq]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.ModularAddition
