/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Workspace
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Gates
import Mathlib.Data.Fintype.EquivFin

/-!
# Complete runtime multiplication coordinates on the original point and paid bank

The runtime native modulus, padding, flags, dirty bits and history all name
actual workspace systems. The three arithmetic words use exactly the selected
original point payload bits. Their old high capacity bits, tails, metadata and
controls remain in the full complement. This module supplies literal physical
coordinates; no action or preparation follows merely from the coordinate map.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeCoordinates

noncomputable section

open QuantumAlg.EncodedBit BinaryLabelEncoding
open QuantumAlg.MAU.Multiplication.RuntimeModulus

/-- All actual fresh bank positions and the three original field-width payloads. -/
abbrev Picks (w : Nat) := Fin (RuntimeWorkspace.widthBudget w) ⊕ (Fin 3 × Fin w)

/-- Flattened physical size of the same bank-first native input encoding. -/
def bankWidth (w : Nat) := w * (w + 1) + (3 * (w + 1) + 2 + w * 2)

def bankEncoding (w : Nat) :
    BinaryLabelEncoding (Bank.History (w + 1) w × Bank.Inputs (w + 1) w) :=
  .prod (Bank.historyEncoding (w + 1) w) (Bank.inputEncoding (w + 1) w)

lemma bankEncoding_width (w : Nat) : (bankEncoding w).width = bankWidth w := by
  change (Bank.historyEncoding (w + 1) w).width +
    (Bank.inputEncoding (w + 1) w).width = _
  rw [Bank.history_width, Bank.input_width]
  rfl

/-- Source-bank address for each actual workspace bit, including the two independent pads. -/
def workspaceIndex (w : Nat) (index : Fin (RuntimeWorkspace.widthBudget w)) : Nat :=
  if index.val < w + 1 then w * (w + 1) + index.val
  else if index.val = w + 1 then w * (w + 1) + (w + 1)
  else if index.val = w + 2 then w * (w + 1) + 2 * (w + 1)
  else if index.val < w + 5 then w * (w + 1) + 3 * (w + 1) + (index.val - (w + 3))
  else if index.val < w + 5 + w then
    w * (w + 1) + 3 * (w + 1) + 2 + 2 * (index.val - (w + 5)) + 1
  else index.val - (w + 5 + w)

/-- Native source/target exclude their high padding bit; multiplier controls are interleaved. -/
def payloadIndex (w : Nat) (selected : Fin 3 × Fin w) : Nat :=
  if selected.1.val = 0 then w * (w + 1) + (w + 1) + 1 + selected.2.val
  else if selected.1.val = 1 then w * (w + 1) + 2 * (w + 1) + 1 + selected.2.val
  else w * (w + 1) + 3 * (w + 1) + 2 + 2 * selected.2.val

lemma workspaceIndex_bound (w : Nat) (index : Fin (RuntimeWorkspace.widthBudget w)) :
    workspaceIndex w index < bankWidth w := by
  have bounded := index.isLt
  unfold RuntimeWorkspace.widthBudget at bounded
  unfold workspaceIndex bankWidth
  split_ifs <;> omega

lemma payloadIndex_bound (w : Nat) (selected : Fin 3 × Fin w) :
    payloadIndex w selected < bankWidth w := by
  have bounded := selected.2.isLt
  unfold payloadIndex bankWidth
  split_ifs <;> omega

lemma workspaceIndex_injective (w : Nat) : Function.Injective (workspaceIndex w) := by
  intro left right same
  apply Fin.ext
  have leftBound := left.isLt
  have rightBound := right.isLt
  unfold RuntimeWorkspace.widthBudget at leftBound rightBound
  unfold workspaceIndex at same
  split_ifs at same <;> omega

lemma payloadIndex_injective (w : Nat) : Function.Injective (payloadIndex w) := by
  rintro ⟨first, left⟩ ⟨second, right⟩ same
  have leftBound := left.isLt
  have rightBound := right.isLt
  fin_cases first <;> fin_cases second <;>
    simp [payloadIndex] at same ⊢ <;> omega

lemma workspace_payload_disjoint (w : Nat) (index : Fin (RuntimeWorkspace.widthBudget w))
    (selected : Fin 3 × Fin w) : workspaceIndex w index ≠ payloadIndex w selected := by
  intro same
  have bounded := index.isLt
  have wordBound := selected.2.isLt
  unfold RuntimeWorkspace.widthBudget at bounded
  unfold workspaceIndex payloadIndex at same
  split_ifs at same <;> omega

/-- This bijection identifies every native wire with exactly one real retained system. -/
def bankPicks (w : Nat) : Picks w ≃ Fin (bankWidth w) :=
  Equiv.ofBijective
    (Sum.elim (fun index => ⟨workspaceIndex w index, workspaceIndex_bound w index⟩)
      (fun selected => ⟨payloadIndex w selected, payloadIndex_bound w selected⟩)) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    constructor
    · intro first second same
      have values := congrArg Fin.val same
      apply ((workspaceIndex_injective w).sumElim (payloadIndex_injective w)
        (workspace_payload_disjoint w))
      cases first <;> cases second <;> exact values
    · simp only [Picks, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      unfold RuntimeWorkspace.widthBudget bankWidth
      omega)

/-- Three physically distinct original point payload roles. -/
abbrev Ports := Fin 3 ↪ WordPort

/-- Select only original low field bits, preserving their true numerical orientation. -/
def payloadWires {w capacity : Nat} (within : w ≤ capacity) (ports : Ports) :
    (Fin 3 × Fin w) ↪ Fin (Frame.encoding capacity).width where
  toFun selected := ((ports selected.1).fieldBit within selected.2.rev).wire
  inj' := by
    rintro ⟨first, left⟩ ⟨second, right⟩ same
    have samePort : ports first = ports second := by
      by_contra different
      exact WordPort.fieldBit_ports_disjoint within (ports first) (ports second)
        different left.rev right.rev same
    have sameRole := ports.injective samePort
    cases sameRole
    have sameBit := Fin.rev_inj.mp
      (WordPort.fieldBit_index_injective within (ports first) same)
    cases sameBit
    rfl

/-- Existing point payloads and the paid prefix occupy disjoint actual positions. -/
def physicalPicks {w capacity : Nat} (within : w ≤ capacity) (ports : Ports) :
    Picks w ↪ Fin (RuntimeWorkspace.prefixEncoding w capacity).width where
  toFun := Sum.elim
    (fun index => Fin.castAdd (Frame.encoding capacity).width
      ((finCongr (RuntimeWorkspace.encoding_width w).symm) index))
    (fun selected => Fin.natAdd (RuntimeWorkspace.encoding w).width
      (payloadWires within ports selected))
  inj' := by
    intro first second same
    cases first with
    | inl left =>
        cases second with
        | inl right =>
            apply congrArg Sum.inl
            exact (finCongr (RuntimeWorkspace.encoding_width w).symm).injective
              (Fin.castAdd_injective _ _ same)
        | inr right =>
            have values := congrArg Fin.val same
            have bounded := ((finCongr (RuntimeWorkspace.encoding_width w).symm) left).isLt
            change ((finCongr (RuntimeWorkspace.encoding_width w).symm) left).val =
              (RuntimeWorkspace.encoding w).width + (payloadWires within ports right).val at values
            omega
    | inr left =>
        cases second with
        | inl right =>
            have values := congrArg Fin.val same
            have bounded := ((finCongr (RuntimeWorkspace.encoding_width w).symm) right).isLt
            change (RuntimeWorkspace.encoding w).width + (payloadWires within ports left).val =
              ((finCongr (RuntimeWorkspace.encoding_width w).symm) right).val at values
            omega
        | inr right =>
            apply congrArg Sum.inr
            exact (payloadWires within ports).injective (Fin.natAdd_injective _ _ same)

/-- The complete actual native bank is a subsystem of this same point/workspace ambient bank. -/
def bankSubsystem {w capacity : Nat} (within : w ≤ capacity) (ports : Ports) :
    WireSubsystem (bankEncoding w) (RuntimeWorkspace.prefixEncoding w capacity) where
  wires := ((finCongr (bankEncoding_width w)).toEmbedding.trans
    (bankPicks w).symm.toEmbedding).trans (physicalPicks within ports)

/-- Every workspace role maps to the exact existing prefix position chosen above. -/
lemma bankSubsystem_workspace {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (index : Fin (RuntimeWorkspace.widthBudget w)) :
    (bankSubsystem within ports).wires
        ((finCongr (bankEncoding_width w)).symm (bankPicks w (Sum.inl index))) =
      physicalPicks within ports (Sum.inl index) := by
  change physicalPicks within ports
    ((bankPicks w).symm ((finCongr (bankEncoding_width w))
      ((finCongr (bankEncoding_width w)).symm (bankPicks w (Sum.inl index))))) = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Every selected point role maps to the actual original low field position. -/
lemma bankSubsystem_payload {w capacity : Nat} (within : w ≤ capacity) (ports : Ports)
    (selected : Fin 3 × Fin w) :
    (bankSubsystem within ports).wires
        ((finCongr (bankEncoding_width w)).symm (bankPicks w (Sum.inr selected))) =
      physicalPicks within ports (Sum.inr selected) := by
  change physicalPicks within ports
    ((bankPicks w).symm ((finCongr (bankEncoding_width w))
      ((finCongr (bankEncoding_width w)).symm (bankPicks w (Sum.inr selected))))) = _
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeCoordinates
