/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Padding
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Window

/-!
# Canonical runtime query addition from the actual loaded zero workspace

The source grouping is derived from its physical modulus, low operands,
independent pads, native work and original E/W readouts. The complete
complement remains arbitrary. The modulus bound comes from the original
fixed-width field specification, including equality at field capacity.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit

private def operandValue {n : Nat}
    (source : MAU.ModularAddition.RuntimeModulus.Registers n) (role : Fin 2) : Fin (2 ^ n) :=
  if role.val = 0 then source.1.2.1.1 else source.1.2.1.2

private lemma operand_get (n : Nat) (role : Fin 2) (index : Fin n)
    (source : MAU.ModularAddition.RuntimeModulus.Registers n) :
    (RuntimeReadout.operandBit n role index).get source =
      (operandValue source role).val.testBit index.val := by
  fin_cases role
  · exact MAU.ModularAddition.RuntimeModulus.swap_abit_get n index source
  · exact MAU.Addition.TTK.ttkRightBit_get n index source.1.2.1

variable (w : Nat) (ports : PortAssignment)

private lemma operand_loaded (p : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1))
    (role : Fin 2) :
    operandValue (((placement w ports).grouping (RuntimeWorkspace.withModulus w p, point)).1.1)
        role =
      MAU.ModularAddition.RuntimeModulus.paddedWord w
        ((words ports ⟨role.val, by omega⟩).fieldValue w point) := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  by_cases low : index.val < w
  · have actual := operand_read w ports role ⟨index.val, low⟩
      (RuntimeWorkspace.withModulus w p, point)
    exact (operand_get (w + 1) role index _).symm.trans actual
  · have last : index = Fin.last w := by
      apply Fin.ext
      change index.val = w
      have bound := index.isLt
      omega
    subst index
    exact ((operand_get (w + 1) role (Fin.last w) _).symm.trans
      (padding_loaded w ports p point role)).trans
        (Nat.testBit_lt_two_pow ((words ports ⟨role.val, by omega⟩).fieldValue w point).isLt).symm

/-- Actual loaded coordinates follow without a separate grouping witness. -/
lemma loaded_source (p : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1)) :
    ((placement w ports).grouping (RuntimeWorkspace.withModulus w p, point)).1 =
      (((p, ((MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.source.fieldValue w point),
        MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.target.fieldValue w point)),
          false)), false),
        ((Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point,
          (Frame.workBit (w + 1)).get point)) := by
  have work := native_work_loaded w ports p point
  apply Prod.ext
  · apply Prod.ext
    · apply Prod.ext
      · exact modulus_read w ports (RuntimeWorkspace.withModulus w p, point)
      · apply Prod.ext
        · exact Prod.ext (operand_loaded w ports p point 0) (operand_loaded w ports p point 1)
        · exact work.1
    · exact work.2
  · exact Prod.ext (control_read w ports (RuntimeWorkspace.withModulus w p, point))
      (work_read w ports (RuntimeWorkspace.withModulus w p, point))

/-- Active addition from the actual loaded workspace restores every selected work coordinate. -/
lemma canonical_loaded (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    let p := spec.extendedWord
    let a := MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.source.fieldValue w point)
    let b := MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.target.fieldValue w point)
    let original := (placement w ports).grouping (RuntimeWorkspace.withModulus w p, point)
    (placement w ports).grouping
        (step w ports (RuntimeWorkspace.withModulus w p, point)) =
      ((((p, ((a, MAU.ModularAddition.RuntimeModulus.sumWord p a b
        (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos spec)), false)), false),
          (true, (Frame.workBit (w + 1)).get point)), original.2) := by
  have actual := loaded_source w ports spec.extendedWord point
  rw [selected] at actual
  exact canonical w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)
    spec.extendedWord
    (MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.source.fieldValue w point))
    (MAU.ModularAddition.RuntimeModulus.paddedWord w (ports.target.fieldValue w point))
    false ((Frame.workBit (w + 1)).get point) actual sourceBound targetBound
    (specification_padded w spec)

/-- The same canonical input is produced by the literal full modulus load on the zero workspace. -/
lemma load_source (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1)) :
    let loaded := GateSpec.stepList
      (StoredWordInput.loadGateList (RuntimeInput.modulusWord w (w + 1)) spec.extendedWord
        (List.finRange (w + 1))) (RuntimeWorkspace.zero w, point)
    (placement w ports).grouping loaded =
      (placement w ports).grouping (RuntimeWorkspace.withModulus w spec.extendedWord, point) := by
  dsimp only
  have loaded := RuntimeInput.full_load_zero w (w + 1) spec.extendedWord
    (RuntimeWorkspace.zero w).2 point
  exact congrArg (placement w ports).grouping loaded

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
