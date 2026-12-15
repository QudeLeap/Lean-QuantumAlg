/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.Doubling.Even.Correction.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Sparse.ModularAddition.Sparse.Resources

/-! # Exact counts for the signed suffixes under low-bit control -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling

noncomputable section

open QuantumAlg.EncodedBit GateSpec ModularAddition

lemma evenCorrection_event_count (params : Parameters) (odd : complement params % 2 = 1)
    (focus : Resource.Event (.quantum AlgorithmGate.model .empty)) :
    ResourcePool.count focus (evenFamilyProgram params odd).eventCost =
      termsCount params focus := by
  rw [evenFamilyProgram, programList_eventCost, ResourcePool.count_ofList, evenFamilyGates]
  refine count_signed_terms params Subtype.val _
    (List.attach_map_subtype_val (terms params)) focus ?_
  intro t
  cases flag : t.val.1 <;> simp only [evenSignedSuffixGates, flag, Bool.false_eq_true,
    ↓reduceIte, List.map_reverse, List.count_reverse, evenSuffix_events]

lemma evenCorrection_cnot_count (params : Parameters) (odd : complement params % 2 = 1) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .cnot)
      (evenFamilyProgram params odd).eventCost = termsCNOTs params := by
  rw [evenCorrection_event_count, termsCount_cnot]

lemma evenCorrection_toffoli_count (params : Parameters) (odd : complement params % 2 = 1) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .toffoli)
      (evenFamilyProgram params odd).eventCost = termsToffolis params := by
  rw [evenCorrection_event_count, termsCount_toffoli]

lemma evenCorrection_x_count (params : Parameters) (odd : complement params % 2 = 1) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty) (.gate .singleQubit)
      (evenFamilyProgram params odd).eventCost = 0 := by
  rw [evenCorrection_event_count, termsCount_x]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Sparse.Doubling
