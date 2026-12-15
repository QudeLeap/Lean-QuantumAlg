/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Canonical

/-!
# Actual field readouts after the loaded runtime modular sum

The low field coordinates read the original point systems. The arithmetic
uses its separate loaded modulus and independent padded operands. Active
addition retains the source field and gives the canonical target residue;
no original capacity high bit is assumed to be a zero padding system.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

variable (w : Nat) (ports : PortAssignment)
  (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (point : Frame.Raw (w + 1))

/-- The actual original source field survives the selected padded modular addition. -/
lemma canonical_loaded_source_value
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    ports.source.fieldValue w
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2 =
        ports.source.fieldValue w point := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := (operand_read w ports 0 index
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))).symm.trans
      (operand_get (w + 1) 0 ⟨index.val, by omega⟩
        (((placement w ports).grouping
          (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))).1.1))
  rw [canonical_loaded w ports spec point selected sourceBound targetBound] at actual
  exact actual

/-- The actual target field is the sum of both original field values modulo the loaded modulus. -/
lemma canonical_loaded_target_value
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    (ports.target.fieldValue w
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2).val =
        ((ports.source.fieldValue w point).val + (ports.target.fieldValue w point).val) %
          spec.modulus := by
  let result : Fin (2 ^ w) :=
    ⟨((ports.source.fieldValue w point).val + (ports.target.fieldValue w point).val) %
        spec.modulus,
      (Nat.mod_lt _ (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos spec)).trans_le
        spec.le_capacity⟩
  have equal : ports.target.fieldValue w
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2 = result := by
    apply Nat.FixedWidth.word_eq_of_testBit_eq
    intro index
    have actual := (operand_read w ports 1 index
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))).symm.trans
        (operand_get (w + 1) 1 ⟨index.val, by omega⟩
          (((placement w ports).grouping
            (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))).1.1))
    rw [canonical_loaded w ports spec point selected sourceBound targetBound] at actual
    exact actual
  exact congrArg Fin.val equal

/-- The same actual target readout has its canonical strict modulus bound. -/
lemma canonical_loaded_target_bound
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    (ports.target.fieldValue w
      (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).2).val <
        spec.modulus := by
  rw [canonical_loaded_target_value w ports spec point selected sourceBound targetBound]
  exact Nat.mod_lt _ (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos spec)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
