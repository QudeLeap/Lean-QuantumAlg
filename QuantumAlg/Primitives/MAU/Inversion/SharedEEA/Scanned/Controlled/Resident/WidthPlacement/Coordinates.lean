/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-! # Basic actual-wire equations of the complete resident-width injection -/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement

noncomputable section

open QuantumAlg.EncodedBit
open BinaryLabelEncoding

lemma append_left {left right targetLeft targetRight : Nat}
    (first : Fin left ↪ Fin targetLeft) (second : Fin right ↪ Fin targetRight) (index : Fin left) :
    append first second (Fin.castAdd right index) = Fin.castAdd targetRight (first index) := by
  change finSumFinEquiv (Sum.map first second
    (finSumFinEquiv.symm (Fin.castAdd right index))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma append_right {left right targetLeft targetRight : Nat}
    (first : Fin left ↪ Fin targetLeft) (second : Fin right ↪ Fin targetRight) (index : Fin right) :
    append first second (Fin.natAdd left index) = Fin.natAdd targetLeft (second index) := by
  change finSumFinEquiv (Sum.map first second
    (finSumFinEquiv.symm (Fin.natAdd left index))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The full complete bit lens follows the same original finite wire map. -/
lemma carrierBit_wire {small large : Nat} (within : small ≤ large)
    (bit : EncodedBit (ControlledResidentFrame.encoding small)) :
    (carrierBit within bit).wire = frameWires within bit.wire := rfl

/-- Wire equality gives the same complete actual read/flip lens on the carrier. -/
lemma carrierBit_eq {small large : Nat} (within : small ≤ large)
    (first : EncodedBit (ControlledResidentFrame.encoding small))
    (second : EncodedBit (ControlledResidentFrame.encoding large))
    (same : frameWires within first.wire = second.wire) :
    carrierBit within first = second :=
  EncodedBit.eq_of_wire_eq _ _ ((carrierBit_wire within first).trans same)


end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement
