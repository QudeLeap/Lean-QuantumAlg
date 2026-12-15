/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Exceptional.Guard

/-!
# Real guard positions outside the ordinary arithmetic input

The saved-history latch is the first bank history position, strictly before
the modulus/source/target root. The original N bit is outside the complete
native bank and both ordinary E/W positions. Their full readouts therefore
survive every ordinary addition input, without arithmetic-domain assumptions.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

namespace Exceptional

noncomputable section

open EncodedBit BinaryLabelEncoding RuntimeCoordinates
open MAU.Multiplication.RuntimeModulus

variable (w : Nat) (positive : 0 < w) (ports : PortAssignment)

private def firstBankWire : Fin (bankEncoding w).width :=
  ⟨0, by rw [bankEncoding_width]; unfold bankWidth; omega⟩

private lemma latch_physical :
    (bankSubsystem (Nat.le_succ w) (words ports)).wires (firstBankWire w positive) =
      (latch w positive).wire := by
  let index : Fin (RuntimeWorkspace.widthBudget w) := ⟨w + 5 + w, by
    have historyPositive : 0 < w * (w + 1) :=
      Nat.mul_pos positive (Nat.zero_lt_succ w)
    unfold RuntimeWorkspace.widthBudget
    omega⟩
  have selected : (finCongr (bankEncoding_width w)).symm
      (bankPicks w (Sum.inl index)) = firstBankWire w positive := by
    apply Fin.ext
    change workspaceIndex w index = 0
    unfold workspaceIndex
    dsimp only [index, Fin.val_mk]
    split_ifs <;> omega
  rw [← selected, bankSubsystem_workspace]
  apply Fin.ext
  change w + 5 + w = (w + 1) + ((1 + (1 + (1 + 1))) + (w + 0))
  omega

private lemma outside_of_native_and_controls
    (bit : EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)))
    (native : ∀ index, nativeWires w ports index ≠ bit.wire)
    (control : (enable w).wire ≠ bit.wire)
    (work : (RuntimeControlled.frameBit w (w + 1) (Frame.workBit (w + 1))).wire ≠ bit.wire) :
    bit.wire ∉ Set.range (subsystem w ports).wires := by
  rintro ⟨index, same⟩
  change Fin ((MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width + 2) at index
  change picks w ports (finSumFinEquiv.symm index) = bit.wire at same
  cases choice : finSumFinEquiv.symm index with
  | inl root =>
      exact native root ((congrArg (picks w ports) choice).symm.trans same)
  | inr flag =>
      have selected := (congrArg (picks w ports) choice).symm.trans same
      fin_cases flag
      · exact control selected
      · exact work selected

/-- The saved-history latch is not a native operand, reduction bit, control or borrowed work bit. -/
lemma latch_outside : (latch w positive).wire ∉ Set.range (subsystem w ports).wires := by
  apply outside_of_native_and_controls w ports (latch w positive)
  · intro index same
    change (bankSubsystem (Nat.le_succ w) (words ports)).wires (rootWire w index) = _ at same
    rw [← latch_physical w positive ports] at same
    have rootSame := (bankSubsystem (Nat.le_succ w) (words ports)).wires.injective same
    have positions := congrArg Fin.val rootSame
    have historyPositive := Nat.mul_pos positive (Nat.zero_lt_succ w)
    change w * (w + 1) + index.val = 0 at positions
    have positivePosition : 0 < w * (w + 1) + index.val :=
      lt_of_lt_of_le historyPositive (Nat.le_add_right _ _)
    exact (Nat.ne_of_gt positivePosition) positions
  · exact (latch_frame_ne w positive
      (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w))).symm
  · exact (latch_frame_ne w positive (Frame.workBit (w + 1))).symm

/-- The original N control is outside all selected payloads and ordinary E/W controls. -/
lemma normal_outside : (normal w).wire ∉ Set.range (subsystem w ports).wires := by
  apply outside_of_native_and_controls w ports (normal w)
  · intro index same
    have separate := RuntimeControlled.suffix_separate (Nat.le_succ w) (words ports)
      (Frame.normalBit (w + 1)) (by
        change (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width + (w + 1) ≤ _
        rw [Frame.normalBit_wire]
        omega)
    exact RuntimeControlled.frameBit_outside (Nat.le_succ w) (words ports)
      (Frame.normalBit (w + 1)) separate ⟨rootWire w index, same⟩
  · exact enable_normal_ne w
  · intro same
    have positions := congrArg Fin.val same
    change (RuntimeWorkspace.encoding w).width + (Frame.workBit (w + 1)).wire.val =
      (RuntimeWorkspace.encoding w).width + (Frame.normalBit (w + 1)).wire.val at positions
    rw [Frame.workBit_wire, Frame.normalBit_wire] at positions
    omega

/-- Ordinary arithmetic retains every saved-history latch value on noncanonical inputs too. -/
lemma ordinary_latch (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (latch w positive).get (RuntimeAddition.step w ports state) = (latch w positive).get state :=
  (subsystem w ports).full_step_other_read (source_total w)
    (RuntimeNative.target_total w (w + 1)) (latch w positive) (latch_outside w positive ports)
    (fun input => (if input.2.1 then
      MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) input.1
        else input.1, input.2)) state

/-- Ordinary arithmetic also retains the actual negative control on every complete input label. -/
lemma ordinary_normal (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (normal w).get (RuntimeAddition.step w ports state) = (normal w).get state :=
  (subsystem w ports).full_step_other_read (source_total w)
    (RuntimeNative.target_total w (w + 1)) (normal w) (normal_outside w ports)
    (fun input => (if input.2.1 then
      MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) input.1
        else input.1, input.2)) state

end

end Exceptional

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
