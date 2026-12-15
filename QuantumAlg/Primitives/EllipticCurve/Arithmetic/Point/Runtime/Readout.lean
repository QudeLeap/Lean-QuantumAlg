/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Native
import all QuantumAlg.Primitives.MAU.Multiplication.RuntimeModulus.Bank.Readout
import all QuantumAlg.Util.Nat.FixedWidth

/-! # Actual operand readouts on the native point/workspace injection -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeReadout

noncomputable section

open QuantumAlg EncodedBit GateSpec BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus
open RuntimeCoordinates

/-- Read the native root without dropping any of the original saved controls or dirty bits. -/
abbrev inputRoot := Bank.nativeInput

/-- The original native root bit keeps its literal source position under all input suffixes. -/
abbrev inputRootBit := Bank.nativeBit

lemma inputRootBit_wire (n count : Nat) (bit : EncodedBit (nativeEncoding n)) :
    (inputRootBit n count bit).wire.val = bit.wire.val := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih

lemma inputRootBit_get (n count : Nat) (bit : EncodedBit (nativeEncoding n))
    (state : Bank.Inputs n count) :
    (inputRootBit n count bit).get state = bit.get (inputRoot n count state) := by
  induction count with
  | zero => rfl
  | succ count ih => exact ih state.1

/-- The same native root bit behind the complete actual history prefix. -/
def rootBit (w : Nat) (bit : EncodedBit (nativeEncoding (w + 1))) :
    EncodedBit (bankEncoding w) :=
  prodRightBit (Bank.historyEncoding (w + 1) w) (Bank.inputEncoding (w + 1) w)
    (inputRootBit (w + 1) w bit)

lemma rootBit_wire (w : Nat) (bit : EncodedBit (nativeEncoding (w + 1))) :
    (rootBit w bit).wire.val = w * (w + 1) + bit.wire.val := by
  change (Bank.historyEncoding (w + 1) w).width +
    (inputRootBit (w + 1) w bit).wire.val = _
  rw [Bank.history_width, inputRootBit_wire]

/-- The original target word is still the second TTK operand. -/
def nativeTargetBit (n : Nat) (index : Fin n) : EncodedBit (nativeEncoding n) :=
  prodLeftBit (QuantumAlg.MAU.ModularAddition.RuntimeModulus.innerEncoding n) .bool
    (prodRightBit (finIdentity n) (QuantumAlg.MAU.Addition.TTK.overflowEncoding n)
      (QuantumAlg.MAU.Addition.TTK.withOverflowBit (QuantumAlg.MAU.Addition.TTK.rightBit n index)))

/-- Source or target denotes one original arithmetic operand, with no modulus/third-port swap. -/
def operandBit (n : Nat) (role : Fin 2) (index : Fin n) :
    EncodedBit (nativeEncoding n) :=
  if role.val = 0 then QuantumAlg.MAU.ModularAddition.RuntimeModulus.abit n index
  else nativeTargetBit n index

lemma operandBit_wire (n : Nat) (role : Fin 2) (index : Fin n) :
    (operandBit n role index).wire.val = n * (role.val + 1) + (n - 1 - index.val) := by
  fin_cases role
  · change n + (n - 1 - index.val) = n * (0 + 1) + (n - 1 - index.val)
    omega
  · change n + (n + (n - 1 - index.val)) = n * (1 + 1) + (n - 1 - index.val)
    omega

/-- Logical low word bit i has the same value regardless of the independently retained pad bit. -/
def lowOperandBit (w : Nat) (role : Fin 2) (index : Fin w) : EncodedBit (bankEncoding w) :=
  rootBit w (operandBit (w + 1) role ⟨index.val, by omega⟩)

private lemma operand_role_position (w : Nat) (role : Fin 2) (index : Fin w) :
    (lowOperandBit w role index).wire =
      (finCongr (bankEncoding_width w)).symm
        (bankPicks w (Sum.inr (⟨role.val, by omega⟩, index.rev))) := by
  apply Fin.ext
  change (rootBit w (operandBit (w + 1) role ⟨index.val, by omega⟩)).wire.val =
    payloadIndex w (⟨role.val, by omega⟩, index.rev)
  rw [rootBit_wire, operandBit_wire]
  have bounded := index.isLt
  fin_cases role <;> simp [payloadIndex, Fin.val_rev] <;> omega

/-- The true original point bit, lifted into the same complete paid-prefix ambient bank. -/
def pointOperandBit {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (role : Fin 2) (index : Fin w) :
    EncodedBit (RuntimeWorkspace.prefixEncoding w capacity) :=
  prodRightBit (RuntimeWorkspace.encoding w) (Frame.encoding capacity)
    ((ports ⟨role.val, by omega⟩).fieldBit within index)

lemma lowOperandBit_physical {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (role : Fin 2) (index : Fin w) :
    (bankSubsystem within ports).wires (lowOperandBit w role index).wire =
      (pointOperandBit within ports role index).wire := by
  rw [operand_role_position, bankSubsystem_payload]
  change Fin.natAdd (RuntimeWorkspace.encoding w).width
    ((ports ⟨role.val, by omega⟩).fieldBit within index.rev.rev).wire = _
  rw [Fin.rev_rev]
  rfl

/-- Arbitrary full labels read the actual original source/target low bits, not synthetic words. -/
lemma lowOperandBit_read {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (role : Fin 2) (index : Fin w) (state : RuntimeWorkspace.Data w × Frame.Raw capacity) :
    (lowOperandBit w role index).get (((RuntimeNative.placement within ports).grouping state).1) =
      ((ports ⟨role.val, by omega⟩).fieldValue w state.2).val.testBit index.val := by
  have actual := (bankSubsystem within ports).full_source_read
    (RuntimeNative.source_total w) (RuntimeNative.target_total w capacity)
    (lowOperandBit w role index) (pointOperandBit within ports role index)
    (lowOperandBit_physical within ports role index) state
  exact actual.trans (WordPort.fieldBit_get within (ports ⟨role.val, by omega⟩) index state.2)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeReadout
