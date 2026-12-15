/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Readout

/-!
# Independent actual padding and native work of the runtime query sum

Both operand high bits belong to the separately prepared workspace. The
original capacity high bits of the point words are distinct retained
systems. Reduction and dirty work also use their real workspace positions.
These readouts identify a loaded zero workspace without assuming that any
original point payload or old point control was initialized to zero.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit BinaryLabelEncoding RuntimeCoordinates

private def padFlag (role : Fin 2) : EncodedBit RuntimeWorkspace.flagsEncoding :=
  if role.val = 0 then prodLeftBit .bool (.prod .bool (.prod .bool .bool)) boolBit
  else prodRightBit .bool (.prod .bool (.prod .bool .bool))
    (prodLeftBit .bool (.prod .bool .bool) boolBit)

private lemma padFlag_wire (role : Fin 2) : (padFlag role).wire.val = role.val := by
  fin_cases role <;> rfl

private lemma padFlag_zero (role : Fin 2) :
    (padFlag role).get (false, (false, (false, false))) = false := by
  fin_cases role <;> rfl

private def workFlag (role : Fin 2) : EncodedBit RuntimeWorkspace.flagsEncoding :=
  prodRightBit .bool (.prod .bool (.prod .bool .bool))
    (prodRightBit .bool (.prod .bool .bool)
      (if role.val = 0 then prodLeftBit .bool .bool boolBit
        else prodRightBit .bool .bool boolBit))

private lemma workFlag_wire (role : Fin 2) : (workFlag role).wire.val = 2 + role.val := by
  fin_cases role <;> rfl

private lemma workFlag_zero (role : Fin 2) :
    (workFlag role).get (false, (false, (false, false))) = false := by
  fin_cases role <;> rfl

private def workspaceFlag (w : Nat) (bit : EncodedBit RuntimeWorkspace.flagsEncoding) :
    EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)) :=
  prodLeftBit (RuntimeWorkspace.encoding w) (Frame.encoding (w + 1))
    (prodRightBit (finIdentity (w + 1))
      (.prod RuntimeWorkspace.flagsEncoding
        (.prod (finIdentity w) (MAU.Multiplication.RuntimeModulus.Bank.historyEncoding (w + 1) w)))
      (prodLeftBit RuntimeWorkspace.flagsEncoding
        (.prod (finIdentity w) (MAU.Multiplication.RuntimeModulus.Bank.historyEncoding (w + 1) w))
        bit))

private lemma workspaceFlag_wire (w : Nat) (bit : EncodedBit RuntimeWorkspace.flagsEncoding) :
    (workspaceFlag w bit).wire.val = w + 1 + bit.wire.val := rfl

variable (w : Nat) (ports : PortAssignment)

private lemma root_workspace (bit : EncodedBit
    (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)))
    (flag : EncodedBit RuntimeWorkspace.flagsEncoding)
    (position : w * (w + 1) + bit.wire.val =
      workspaceIndex w ⟨w + 1 + flag.wire.val, by
        have bounded := flag.wire.isLt
        change flag.wire.val < 4 at bounded
        unfold RuntimeWorkspace.widthBudget
        omega⟩) :
    (subsystem w ports).wires (Fin.castAdd 2 bit.wire) = (workspaceFlag w flag).wire := by
  let location : Fin (RuntimeWorkspace.widthBudget w) := ⟨w + 1 + flag.wire.val, by
    have bounded := flag.wire.isLt
    change flag.wire.val < 4 at bounded
    unfold RuntimeWorkspace.widthBudget
    omega⟩
  have selected : rootWire w bit.wire =
      (finCongr (bankEncoding_width w)).symm (bankPicks w (.inl location)) :=
    Fin.ext position
  rw [subsystem_root, selected, bankSubsystem_workspace]
  apply Fin.ext
  rfl

/-- Operand high positions are the two independent actual workspace pads. -/
lemma padding_physical (role : Fin 2) :
    (subsystem w ports).wires (Fin.castAdd 2
        (RuntimeReadout.operandBit (w + 1) role (Fin.last w)).wire) =
      (workspaceFlag w (padFlag role)).wire := by
  apply root_workspace
  rw [RuntimeReadout.operandBit_wire]
  fin_cases role <;> simp only [padFlag_wire, Fin.val_last]
  · change w * (w + 1) + ((w + 1) * (0 + 1) + (w + 1 - 1 - w)) =
      workspaceIndex w ⟨w + 1, _⟩
    simp only [workspaceIndex, Nat.lt_irrefl, ↓reduceIte]
    omega
  · simp only [workspaceIndex, show ¬ w + 1 + 1 < w + 1 by omega,
      show w + 1 + 1 ≠ w + 1 by omega, show w + 1 + 1 = w + 2 by omega, ↓reduceIte]
    omega

/-- Actual loaded workspace supplies zero pads independently of all old point high bits. -/
lemma padding_loaded (p : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1)) (role : Fin 2) :
    (RuntimeReadout.operandBit (w + 1) role (Fin.last w)).get
      (((placement w ports).grouping (RuntimeWorkspace.withModulus w p, point)).1.1) = false := by
  have actual := (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (prodLeftBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) ExternalWord.flags
      (RuntimeReadout.operandBit (w + 1) role (Fin.last w)))
    (workspaceFlag w (padFlag role)) (padding_physical w ports role)
    (RuntimeWorkspace.withModulus w p, point)
  exact actual.trans (padFlag_zero role)

private def nativeWork (w : Nat) (role : Fin 2) :
    EncodedBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) :=
  if role.val = 0 then MAU.ModularAddition.RuntimeModulus.flag (w + 1)
  else MAU.ModularAddition.RuntimeModulus.dirty (w + 1)

private lemma nativeWork_wire (role : Fin 2) :
    (nativeWork w role).wire.val = 3 * (w + 1) + role.val := by
  fin_cases role
  · change (w + 1) + ((w + 1) + (w + 1)) = 3 * (w + 1) + 0
    omega
  · change ((w + 1) + ((w + 1) + (w + 1) + 1)) + 0 = 3 * (w + 1) + 1
    omega

private lemma work_physical (role : Fin 2) :
    (subsystem w ports).wires (Fin.castAdd 2 (nativeWork w role).wire) =
      (workspaceFlag w (workFlag role)).wire := by
  apply root_workspace
  rw [nativeWork_wire]
  simp only [workspaceIndex, workFlag_wire]
  have bounded := role.isLt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  omega

/-- Both native work coordinates are the original independently prepared zero coordinates. -/
lemma native_work_loaded (p : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1)) :
    let source := ((placement w ports).grouping (RuntimeWorkspace.withModulus w p, point)).1.1
    source.1.2.2 = false ∧ source.2 = false := by
  have actual (role : Fin 2) := (subsystem w ports).full_source_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (prodLeftBit (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)) ExternalWord.flags
      (nativeWork w role))
    (workspaceFlag w (workFlag role)) (work_physical w ports role)
    (RuntimeWorkspace.withModulus w p, point)
  exact ⟨(actual 0).trans (workFlag_zero 0), (actual 1).trans (workFlag_zero 1)⟩

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
