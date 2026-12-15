/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field.Bounds
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Numeric
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Preservation

/-!
# Full physical payloads after runtime modular addition

Each original high payload bit remains in the actual complementary register.
The complete source word is retained even when its high bit is nonzero.
A target bound on the full input supplies the zero high bit needed to extend
the canonical low-field output bound to the complete output word.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

variable (w : Nat) (ports : PortAssignment)

private lemma high_bit_separate (port : WordPort) :
    RuntimeControlled.PayloadSeparate (Nat.le_succ w) (words ports)
      (port.bit (w + 1) (Fin.last w)) := by
  intro role index
  by_cases samePort : words ports role = port
  · rw [samePort]
    intro same
    have sameIndex := port.bit_index_injective (w + 1) same
    have positions := congrArg Fin.val sameIndex
    change index.val = w at positions
    have bounded := index.isLt
    omega
  · exact WordPort.bit_ports_disjoint (w + 1) (words ports role) port samePort
      (Frame.Field.index (Nat.le_succ w) index) (Fin.last w)

/-- Every original high payload bit retains its real value, including the value one. -/
lemma high_bit_preserved (port : WordPort)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (port.bit (w + 1) (Fin.last w)).get (step w ports state).2 =
      (port.bit (w + 1) (Fin.last w)).get state.2 :=
  frameBit_preserved w ports _ (high_bit_separate w ports port) state

/-- Canonical active addition retains the entire source word, without a zero high-bit premise. -/
lemma canonical_loaded_source_word (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    ports.source.value
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2 =
        ports.source.value point := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < w
  · have actual := congrArg (fun value : Fin (2 ^ w) => value.val.testBit index.val)
      (canonical_loaded_source_value w ports spec point selected sourceBound targetBound)
    exact (Frame.Field.lowWord_testBit w _ ⟨index.val, low⟩).symm.trans
      (actual.trans (Frame.Field.lowWord_testBit w _ ⟨index.val, low⟩))
  · have last : index = Fin.last w := by
      apply Fin.ext
      have bounded := index.isLt
      change index.val = w
      omega
    subst index
    exact (WordPort.bit_get (w + 1) ports.source (Fin.last w) _).symm.trans
      ((high_bit_preserved w ports ports.source
        (RuntimeWorkspace.withModulus w spec.extendedWord, point)).trans
          (WordPort.bit_get (w + 1) ports.source (Fin.last w) point))

/-- A bounded complete target input yields a bounded complete target output of the actual sum. -/
lemma canonical_loaded_target_word_bound (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.value point).val < spec.modulus) :
    (ports.target.value
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2).val <
        spec.modulus := by
  have targetLow : (ports.target.fieldValue w point).val < spec.modulus := by
    rw [WordPort.fieldValue_val_of_lt w ports.target point
      (targetBound.trans_le spec.le_capacity)]
    exact targetBound
  apply WordPort.value_bound_of_field_bound_and_high_bit_false w spec.modulus ports.target
  · exact canonical_loaded_target_bound w ports spec point selected sourceBound targetLow
  · exact (high_bit_preserved w ports ports.target
      (RuntimeWorkspace.withModulus w spec.extendedWord, point)).trans
        (WordPort.high_bit_false_of_value_bound w spec.modulus ports.target point
          spec.le_capacity targetBound)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
