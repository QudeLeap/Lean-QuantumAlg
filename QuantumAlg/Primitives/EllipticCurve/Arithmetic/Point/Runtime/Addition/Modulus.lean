/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Exceptional.Program

/-!
# Full modulus retention through both native query controls

Ordinary controlled addition preserves every bit of its quantum modulus on
arbitrary complete labels. Routing the control to the saved-history latch
and surrounding it with the actual negative-control guards preserves the
same word, including its high bit. Neither statement assumes clean work,
canonical operands, or a zero latch.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit

/-- The complete original modulus survives every active or inactive native addition. -/
lemma runtimeAddition_step_modulus (w : Nat) (ports : PortAssignment)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (step w ports state).1.1 = state.1.1 := by
  calc
    _ = ((placement w ports).grouping (step w ports state)).1.1.1.1 :=
      (modulus_read w ports (step w ports state)).symm
    _ = (if ((placement w ports).grouping state).1.2.1 then
        MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1)
          ((placement w ports).grouping state).1.1
      else ((placement w ports).grouping state).1.1).1.1 :=
      congrArg (fun pair => pair.1.1.1.1) (grouped_step w ports state)
    _ = ((placement w ports).grouping state).1.1.1.1 := by
      split_ifs
      · simpa only [MAU.ModularAddition.RuntimeModulus.body_step] using
          (MAU.ModularAddition.RuntimeModulus.body_retained (w + 1)
            ((placement w ports).grouping state).1.1).1
      · rfl
    _ = state.1.1 := modulus_read w ports state

namespace Exceptional

variable (w : Nat) (positive : 0 < w)

private lemma modulus_enable_ne (index : Fin (w + 1)) :
    (RuntimeInput.modulusBit w (w + 1) index).wire ≠ (enable w).wire := by
  intro same
  have positions := congrArg Fin.val same
  change w - index.val = (RuntimeWorkspace.encoding w).width +
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).wire.val at positions
  rw [RuntimeWorkspace.encoding_width] at positions
  unfold RuntimeWorkspace.widthBudget at positions
  omega

private lemma modulus_latch_ne (index : Fin (w + 1)) :
    (RuntimeInput.modulusBit w (w + 1) index).wire ≠ (latch w positive).wire := by
  intro same
  have positions := congrArg Fin.val same
  change w - index.val = (w + 1) + ((1 + (1 + (1 + 1))) + (w + 0)) at positions
  omega

private lemma relocation_modulus (index : Fin (w + 1)) :
    (relocation w positive).placeBit (RuntimeInput.modulusBit w (w + 1) index) =
      RuntimeInput.modulusBit w (w + 1) index := by
  apply EncodedBit.eq_of_wire_eq
  exact (FullPlacement.ofWires_placeBit_wire _ _ _ _ _ _).trans
    (Equiv.swap_apply_of_ne_of_ne (modulus_enable_ne w index)
      (modulus_latch_ne w positive index))

private lemma body_modulus (ports : PortAssignment)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (bodyStep w positive ports state).1.1 = state.1.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have retained : ∀ label : RuntimeWorkspace.Data w × Frame.Raw (w + 1),
      (RuntimeInput.modulusBit w (w + 1) index).get (RuntimeAddition.step w ports label) =
        (RuntimeInput.modulusBit w (w + 1) index).get label := by
    intro label
    rw [RuntimeInput.modulusBit_get, RuntimeInput.modulusBit_get,
      runtimeAddition_step_modulus]
  have actual := placed_preserves (relocation w positive) (RuntimeAddition.step w ports)
    (RuntimeInput.modulusBit w (w + 1) index) (RuntimeInput.modulusBit w (w + 1) index)
    (relocation_modulus w positive index) retained state
  simpa only [bodyStep, RuntimeInput.modulusBit_get] using actual

private lemma guard_modulus (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (GateSpec.stepList (guard w positive) state).1.1 = state.1.1 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual : (RuntimeInput.modulusBit w (w + 1) index).get
      (GateSpec.stepList (guard w positive) state) =
        (RuntimeInput.modulusBit w (w + 1) index).get state := by
    rw [guard_step]
    split
    · exact get_flip_of_wire_ne _ _ (modulus_latch_ne w positive index).symm state
    · rfl
  simpa only [RuntimeInput.modulusBit_get] using actual

/-- The routed sum and both real guards retain the entire modulus for every latch value. -/
lemma runtimeExceptionalAddition_step_modulus (ports : PortAssignment)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (step w positive ports state).1.1 = state.1.1 := by
  rw [step, guard_modulus, body_modulus, guard_modulus]

end Exceptional

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
