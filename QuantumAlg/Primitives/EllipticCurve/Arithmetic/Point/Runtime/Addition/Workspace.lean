/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Canonical
import all QuantumAlg.Components.Encoded.BitGates.StateEquality

/-!
# Complete workspace restoration after runtime modular addition

The native modular sum restores its separate modulus, padding and work flags
on canonical active inputs. Its complete multiplier workspace and saved history
belong to the physical complement and remain unchanged on arbitrary inputs.
The independent padding positions are separate from the original point words.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit BinaryLabelEncoding RuntimeCoordinates

private def workspaceTailEncoding (w : Nat) :=
  BinaryLabelEncoding.prod (finIdentity w)
    (MAU.Multiplication.RuntimeModulus.Bank.historyEncoding (w + 1) w)

private lemma workspaceTail_total (w : Nat) :
    Function.Surjective (workspaceTailEncoding w).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _ (fun label => ⟨label, rfl⟩)
    (RuntimeNative.history_total (w + 1) w)

private def workspaceTailBit (w : Nat) (bit : EncodedBit (workspaceTailEncoding w)) :
    EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)) :=
  prodLeftBit (RuntimeWorkspace.encoding w) (Frame.encoding (w + 1))
    (prodRightBit (finIdentity (w + 1))
      (.prod RuntimeWorkspace.flagsEncoding (workspaceTailEncoding w))
      (prodRightBit RuntimeWorkspace.flagsEncoding (workspaceTailEncoding w) bit))

private lemma workspaceTailBit_wire (w : Nat) (bit : EncodedBit (workspaceTailEncoding w)) :
    (workspaceTailBit w bit).wire.val = w + 5 + bit.wire.val := by
  change (w + 1) + (4 + bit.wire.val) = _
  omega

variable (w : Nat) (ports : PortAssignment)

private lemma workspaceTail_outside (bit : EncodedBit (workspaceTailEncoding w)) :
    (workspaceTailBit w bit).wire ∉ Set.range (subsystem w ports).wires := by
  let location : Fin (RuntimeWorkspace.widthBudget w) := ⟨w + 5 + bit.wire.val, by
    have bounded := bit.wire.isLt
    change bit.wire.val < w +
      (MAU.Multiplication.RuntimeModulus.Bank.historyEncoding (w + 1) w).width at bounded
    rw [MAU.Multiplication.RuntimeModulus.Bank.history_width] at bounded
    unfold RuntimeWorkspace.widthBudget
    omega⟩
  have physical : (bankSubsystem (Nat.le_succ w) (words ports)).wires
      ((finCongr (bankEncoding_width w)).symm (bankPicks w (.inl location))) =
        (workspaceTailBit w bit).wire := by
    rw [bankSubsystem_workspace]
    apply Fin.ext
    exact (workspaceTailBit_wire w bit).symm
  have outside : ∀ selected :
      Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width ⊕ Fin 2,
      picks w ports selected ≠ (workspaceTailBit w bit).wire := by
    intro selected same
    rcases selected with native | flag
    · have original := (bankSubsystem (Nat.le_succ w) (words ports)).wires.injective
        (same.trans physical.symm)
      have positions := congrArg Fin.val original
      change w * (w + 1) + native.val = workspaceIndex w location at positions
      have nativeBound : native.val < 3 * (w + 1) + 2 :=
        lt_of_lt_of_eq native.isLt (native_width w)
      have locationBound := location.isLt
      have locationAfter : w + 5 ≤ location.val := by dsimp only [location]; omega
      unfold RuntimeWorkspace.widthBudget at locationBound
      unfold workspaceIndex at positions
      split_ifs at positions <;> omega
    · have positions := congrArg Fin.val same
      have bounded : w + 5 + bit.wire.val < (RuntimeWorkspace.encoding w).width := by
        rw [RuntimeWorkspace.encoding_width]
        exact location.isLt
      fin_cases flag
      · change (RuntimeWorkspace.encoding w).width +
          (ordinaryControls w ports).control.wire.val =
            (workspaceTailBit w bit).wire.val at positions
        rw [workspaceTailBit_wire] at positions
        omega
      · change (RuntimeWorkspace.encoding w).width +
          (ordinaryControls w ports).work.wire.val =
            (workspaceTailBit w bit).wire.val at positions
        rw [workspaceTailBit_wire] at positions
        omega
  rintro ⟨index, same⟩
  exact outside (finSumFinEquiv.symm index) same

/-- All multiplier workspace and saved history retain their complete original joint label. -/
lemma workspaceTail_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (step w ports state).1.2.2 = state.1.2.2 := by
  apply state_eq_of_get_eq (workspaceTail_total w)
  intro bit
  exact (subsystem w ports).full_step_other_read (source_total w)
    (RuntimeNative.target_total w (w + 1)) (workspaceTailBit w bit)
    (workspaceTail_outside w ports bit)
    (fun label =>
      (if label.2.1 then
          MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) label.1 else label.1,
        label.2)) state

private lemma padding_read (role : Fin 2)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (operandValue (((placement w ports).grouping state).1.1) role).val.testBit w =
      (padFlag role).get state.1.2.1 := by
  have actual := (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (prodLeftBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) ExternalWord.flags
      (RuntimeReadout.operandBit (w + 1) role (Fin.last w)))
    (workspaceFlag w (padFlag role)) (padding_physical w ports role) state
  exact (operand_get (w + 1) role (Fin.last w) _).symm.trans actual

private lemma native_work_read (role : Fin 2)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (nativeWork w role).get (((placement w ports).grouping state).1.1) =
      (workFlag role).get state.1.2.1 :=
  (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (prodLeftBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) ExternalWord.flags
      (nativeWork w role))
    (workspaceFlag w (workFlag role)) (work_physical w ports role) state

/-- Both independent pads and both native work flags return to zero after a canonical sum. -/
lemma canonical_loaded_flags (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).1.2.1 =
      (false, (false, (false, false))) := by
  have pads (role : Fin 2) := padding_read w ports role
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))
  have work (role : Fin 2) := native_work_read w ports role
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))
  have sourcePad := pads 0
  have targetPad := pads 1
  have reduction := work 0
  have dirty := work 1
  have output := canonical_loaded w ports spec point selected sourceBound targetBound
  rw [output] at sourcePad targetPad reduction dirty
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext reduction.symm dirty.symm))
  · exact sourcePad.symm.trans
      (Nat.testBit_lt_two_pow (ports.source.fieldValue w point).isLt)
  · exact targetPad.symm.trans (Nat.testBit_lt_two_pow
      ((Nat.mod_lt _ (ClassicalAlgorithms.Modular.modulusSpec_modulus_pos spec)).trans_le
        spec.le_capacity))

/-- Canonical addition restores every real workspace system beside the updated point. -/
lemma canonical_loaded_workspace (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (point : Frame.Raw (w + 1))
    (selected : (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).get point = true)
    (sourceBound : (ports.source.fieldValue w point).val < spec.modulus)
    (targetBound : (ports.target.fieldValue w point).val < spec.modulus) :
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)).1 =
      RuntimeWorkspace.withModulus w spec.extendedWord := by
  refine Prod.ext ?_ (Prod.ext
    (canonical_loaded_flags w ports spec point selected sourceBound targetBound)
    (workspaceTail_preserved w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point)))
  have actual := modulus_read w ports
    (step w ports (RuntimeWorkspace.withModulus w spec.extendedWord, point))
  rw [canonical_loaded w ports spec point selected sourceBound targetBound] at actual
  exact actual.symm

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
