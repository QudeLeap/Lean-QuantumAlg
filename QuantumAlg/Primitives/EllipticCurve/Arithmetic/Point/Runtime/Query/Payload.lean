/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Query.Numeric
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Payload
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Word

/-!
# Complete payload words through the ordinary runtime query body

The actual whole-digit enable and stream placement retain every payload bit.
Consequently the body exposes the same full words as its actual native addition,
including the original high bits. The third word is unchanged for arbitrary
inputs; canonical active addition retains the source and bounds the complete
target when its complete input is bounded. These are statements about the body
between lookup and unlookup, with the arithmetic conditions explicit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery

noncomputable section

open EncodedBit

private lemma enabled_word {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (port : WordPort) (state : RuntimeBank.Prefix w) :
    port.value (numericEnabled stream width bounded state).2.1 = port.value state.2.1 := by
  simpa only [numericEnabled] using
    Window.Enable.step_word_of_disjoint (w + 1) stream width bounded port
      (Call.Phase.Enable.window_word_ne (w + 1) (Nat.zero_lt_succ w) port) state.2

private lemma stream_word (w : Nat) (stream : Fin 2) (port : WordPort)
    (state : RuntimeBank.Prefix w) :
    port.value ((streamPlacement w stream).grouping state).2.1 = port.value state.2.1 := by
  rw [streamPlacement_grouping, Window.streamPlacement_grouping]
  split_ifs <;> cases port <;> rfl

private lemma stream_symm_word (w : Nat) (stream : Fin 2) (port : WordPort)
    (state : RuntimeBank.Prefix w) :
    port.value ((streamPlacement w stream).grouping.symm state).2.1 =
      port.value state.2.1 := by
  have actual := congrArg (fun label : RuntimeBank.Prefix w => port.value label.2.1)
    ((streamPlacement w stream).grouping.apply_symm_apply state)
  rw [stream_word] at actual
  exact actual

/-- The true selected native input retains every bit of each original payload word. -/
lemma ordinaryNumericInput_word {w : Nat} (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (port : WordPort) (state : RuntimeBank.Prefix w) :
    port.value (ordinaryNumericInput stream width bounded state).2.1 =
      port.value state.2.1 := by
  unfold ordinaryNumericInput
  rw [stream_word, enabled_word]

/-- Each complete body word is the word produced by the same actual selected native addition. -/
lemma ordinaryBodyStep_word_value {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (port : WordPort) (state : RuntimeBank.Prefix w) :
    port.value (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1 =
      port.value (RuntimeAddition.step w (Window.QueryColumns.assignment occurrence)
        ((ordinaryNumericInput stream width bounded state).1,
          (ordinaryNumericInput stream width bounded state).2.1)).2 := by
  change port.value (numericEnabled stream width bounded
    (placedPointStep w positive stream occurrence
      (numericEnabled stream width bounded state))).2.1 = _
  rw [enabled_word, placedPointStep_ordinary w positive stream occurrence ordinary]
  change port.value ((streamPlacement w stream).grouping.symm
    (RuntimeAddition.windowStep w (Window.QueryColumns.assignment occurrence)
      (ordinaryNumericInput stream width bounded state))).2.1 = _
  rw [stream_symm_word]
  rfl

/-- The complete third word survives every ordinary body, without a cleanliness or range premise. -/
lemma ordinaryBodyStep_multiplier_word {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (state : RuntimeBank.Prefix w) :
    (Window.QueryColumns.assignment occurrence).multiplier.value
        (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1 =
      (Window.QueryColumns.assignment occurrence).multiplier.value state.2.1 := by
  rw [ordinaryBodyStep_word_value positive stream width bounded occurrence ordinary]
  exact (RuntimeAddition.multiplier_word_preserved w
    (Window.QueryColumns.assignment occurrence)
    ((ordinaryNumericInput stream width bounded state).1,
      (ordinaryNumericInput stream width bounded state).2.1)).trans
    (ordinaryNumericInput_word stream width bounded _ state)

/-- Every original physical high bit keeps its actual value through the entire ordinary body. -/
lemma ordinaryBodyStep_high_bit {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (port : WordPort) (state : RuntimeBank.Prefix w) :
    (port.bit (w + 1) (Fin.last w)).get
        (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1 =
      (port.bit (w + 1) (Fin.last w)).get state.2.1 := by
  have retained := RuntimeAddition.high_bit_preserved w
    (Window.QueryColumns.assignment occurrence) port
    ((ordinaryNumericInput stream width bounded state).1,
      (ordinaryNumericInput stream width bounded state).2.1)
  simp only [WordPort.bit_get] at retained ⊢
  rw [ordinaryBodyStep_word_value positive stream width bounded occurrence ordinary,
    retained, ordinaryNumericInput_word]

/-- Canonical active arithmetic retains the complete source, even when its original high bit
is nonzero. -/
lemma ordinaryBodyStep_source_word {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (state : RuntimeBank.Prefix w)
    (loaded : (ordinaryNumericInput stream width bounded state).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord)
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 = true)
    (sourceBound : ((Window.QueryColumns.assignment occurrence).source.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus)
    (targetBound : ((Window.QueryColumns.assignment occurrence).target.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus) :
    (Window.QueryColumns.assignment occurrence).source.value
        (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1 =
      (Window.QueryColumns.assignment occurrence).source.value state.2.1 := by
  rw [ordinaryBodyStep_word_value positive stream width bounded occurrence ordinary, loaded]
  exact (RuntimeAddition.canonical_loaded_source_word w
    (Window.QueryColumns.assignment occurrence) spec
    (ordinaryNumericInput stream width bounded state).2.1 selected sourceBound targetBound).trans
    (ordinaryNumericInput_word stream width bounded _ state)

/-- A complete input target bound gives the complete active output bound, including its high bit. -/
lemma ordinaryBodyStep_target_word_bound {w : Nat} (positive : 0 < w) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15) (occurrence : Fin 6) (ordinary : occurrence.val ≠ 3)
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (state : RuntimeBank.Prefix w)
    (loaded : (ordinaryNumericInput stream width bounded state).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord)
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get
      (ordinaryNumericInput stream width bounded state).2.1 = true)
    (sourceBound : ((Window.QueryColumns.assignment occurrence).source.fieldValue w
      (ordinaryNumericInput stream width bounded state).2.1).val < spec.modulus)
    (targetBound : ((Window.QueryColumns.assignment occurrence).target.value state.2.1).val <
      spec.modulus) :
    ((Window.QueryColumns.assignment occurrence).target.value
      (runtimeQueryBodyStep w positive stream width bounded occurrence state).2.1).val <
        spec.modulus := by
  rw [ordinaryBodyStep_word_value positive stream width bounded occurrence ordinary, loaded]
  apply RuntimeAddition.canonical_loaded_target_word_bound w
    (Window.QueryColumns.assignment occurrence) spec
    (ordinaryNumericInput stream width bounded state).2.1 selected sourceBound
  rw [ordinaryNumericInput_word]
  exact targetBound

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeQuery
