/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Carrier
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Layout

/-!
# Actual retained metadata lenses under resident-width placement

All four length words retain numerical significance. All five internal flags,
both complete scan words and the conjunction bit keep their actual physical
roles. The equalities hold on arbitrary carrier states and introduce no
zero, canonical-value, or independence premise.
-/

namespace QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement

noncomputable section

open QuantumAlg.EncodedBit BinaryLabelEncoding
open ControlledResidentReuse.WidthPlacement

variable {small large : Nat} (within : small ≤ large)

/-- The coefficient length retains its actual numerical significance. -/
lemma carrier_coefficientLengthBit (index : Fin small.size) :
    carrierBit within (registerBit small (coefficientLengthBit small index)) =
      registerBit large
        (coefficientLengthBit large (binaryWord (Nat.size_le_size within) index)) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.castAdd 5
            (Fin.castAdd (small.size + small.size) (Fin.castAdd small.size index))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- Placement selects the same actual quotientLengthBit value at equal numerical significance. -/
lemma carrier_quotientLengthBit (index : Fin small.size) :
    carrierBit within (registerBit small (quotientLengthBit small index)) =
      registerBit large (quotientLengthBit large (binaryWord (Nat.size_le_size within) index)) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.castAdd 5
            (Fin.castAdd (small.size + small.size) (Fin.natAdd small.size index))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- Placement selects the same actual divisorLengthBit value at equal numerical significance. -/
lemma carrier_divisorLengthBit (index : Fin small.size) :
    carrierBit within (registerBit small (divisorLengthBit small index)) =
      registerBit large (divisorLengthBit large (binaryWord (Nat.size_le_size within) index)) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.castAdd 5
            (Fin.natAdd (small.size + small.size) (Fin.castAdd small.size index))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- Placement selects the same actual shiftBit value at equal numerical significance. -/
lemma carrier_shiftBit (index : Fin small.size) :
    carrierBit within (registerBit small (shiftBit small index)) =
      registerBit large (shiftBit large (binaryWord (Nat.size_le_size within) index)) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.castAdd 5
            (Fin.natAdd (small.size + small.size) (Fin.natAdd small.size index))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The original internal phase1Bit is retained without a value premise. -/
lemma carrier_phase1Bit :
    carrierBit within (registerBit small (phase1Bit small)) =
      registerBit large (phase1Bit large) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.natAdd ((small.size + small.size) + (small.size + small.size))
            (Fin.castAdd 1 (Fin.castAdd 2 (Fin.castAdd 1 (⟨0, by decide⟩ : Fin 1))))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The original internal phase2Bit is retained without a value premise. -/
lemma carrier_phase2Bit :
    carrierBit within (registerBit small (phase2Bit small)) =
      registerBit large (phase2Bit large) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.natAdd ((small.size + small.size) + (small.size + small.size))
            (Fin.castAdd 1 (Fin.castAdd 2 (Fin.natAdd 1 (⟨0, by decide⟩ : Fin 1))))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The original internal signBit is retained without a value premise. -/
lemma carrier_signBit :
    carrierBit within (registerBit small (signBit small)) =
      registerBit large (signBit large) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.natAdd ((small.size + small.size) + (small.size + small.size))
            (Fin.castAdd 1 (Fin.natAdd 2 (Fin.castAdd 1 (⟨0, by decide⟩ : Fin 1))))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The original internal iterationBit is retained without a value premise. -/
lemma carrier_iterationBit :
    carrierBit within (registerBit small (iterationBit small)) =
      registerBit large (iterationBit large) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.natAdd ((small.size + small.size) + (small.size + small.size))
            (Fin.castAdd 1 (Fin.natAdd 2 (Fin.natAdd 1 (⟨0, by decide⟩ : Fin 1))))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The original internal controlBit is retained without a value premise. -/
lemma carrier_controlBit :
    carrierBit within (registerBit small (controlBit small)) =
      registerBit large (controlBit large) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small (Fin.castAdd (poolEncoding small).width
        (Fin.natAdd ((small + 3) + (small + 3))
          (Fin.natAdd ((small.size + small.size) + (small.size + small.size))
            (Fin.natAdd 4 (⟨0, by decide⟩ : Fin 1))))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The address word's actual lens inside the unchanged scan pool. -/
def addressPoolBit (width : Nat) (index : Fin (width.size + 1)) :
    EncodedBit (poolEncoding width) :=
  prodLeftBit (wordEncoding (width.size + 1))
    (.prod (wordEncoding (width.size + 1)) .bool) (wordBit index)

/-- The prefix word's actual lens inside the unchanged scan pool. -/
def prefixPoolBit (width : Nat) (index : Fin (width.size + 1)) :
    EncodedBit (poolEncoding width) :=
  prodRightBit (wordEncoding (width.size + 1))
    (.prod (wordEncoding (width.size + 1)) .bool)
    (prodLeftBit (wordEncoding (width.size + 1)) .bool (wordBit index))

/-- The conjunction is a real retained pool system, independent of both pool words. -/
def conjunctionPoolBit (width : Nat) : EncodedBit (poolEncoding width) :=
  prodRightBit (wordEncoding (width.size + 1))
    (.prod (wordEncoding (width.size + 1)) .bool)
    (prodRightBit (wordEncoding (width.size + 1)) .bool boolBit)

/-- The actual address pool retains numerical significance. -/
lemma carrier_addressPoolBit (index : Fin (small.size + 1)) :
    carrierBit within (poolBit small (addressPoolBit small index)) =
      poolBit large (addressPoolBit large
        (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) index)) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small
        (Fin.natAdd (SharedEEA.encoding small).width (Fin.castAdd (small.size + 1 + 1) index)))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- The actual prefix pool retains numerical significance. -/
lemma carrier_prefixPoolBit (index : Fin (small.size + 1)) :
    carrierBit within (poolBit small (prefixPoolBit small index)) =
      poolBit large (prefixPoolBit large
        (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) index)) := by
  apply carrierBit_eq
  change frameWires within (Fin.castAdd 3 (Fin.castAdd small
        (Fin.natAdd (SharedEEA.encoding small).width
          (Fin.natAdd (small.size + 1) (Fin.castAdd 1 index))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

/-- Placement retains the actual conjunction lens for every complete carrier state. -/
lemma carrier_conjunctionPoolBit :
    carrierBit within (poolBit small (conjunctionPoolBit small)) =
      poolBit large (conjunctionPoolBit large) := by
  apply carrierBit_eq
  change frameWires within
    (Fin.castAdd 3 (Fin.castAdd small
      (Fin.natAdd (SharedEEA.encoding small).width
        (Fin.natAdd (small.size + 1) (Fin.natAdd (small.size + 1)
          (⟨0, by decide⟩ : Fin 1)))))) = _
  unfold frameWires
  repeat' first | erw [append_left] | erw [append_right]
  all_goals rfl

end

end QuantumAlg.MAU.Inversion.SharedEEA.Scanned.ControlledResidentWidthPlacement
