/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Util.Nat.FixedWidth.Window.Chronology

/-!
# Actual chronological window coordinates at an arbitrary exponent capacity

Each stream uses sixteen-bit digits and its actual shorter high tail. A
one-bit digit has no address bits: its sole source bit is an independent
enable. Logical rows remain distinct from their high-to-low execution order.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling

open QuantumAlg.Nat.FixedWidth.Window

/-- Number of actual digits in either exponent stream. -/
def windowCount (totalBits : Nat) : Nat := Chronology.windowCount totalBits 16

/-- An actual source stream and its logical unsigned digit. -/
structure WindowIndex (totalBits : Nat) where
  /-- Generator stream first, followed by the inverse-target stream. -/
  stream : Fin 2
  /-- Unsigned digit position before chronological reversal. -/
  logical : Fin (windowCount totalBits)

namespace WindowIndex

variable {totalBits : Nat}

/-- Complete digits precede the possible shorter high tail in logical order. -/
def full (index : WindowIndex totalBits) : Prop := index.logical.val < totalBits / 16

instance (index : WindowIndex totalBits) : Decidable index.full :=
  inferInstanceAs (Decidable (index.logical.val < totalBits / 16))

/-- The actual source width includes the independent high enable bit. -/
def activeWidth (index : WindowIndex totalBits) : Nat :=
  Chronology.activeWidth totalBits 16 index.logical.val

/-- The table address omits exactly the independent high enable bit. -/
def lowerWidth (index : WindowIndex totalBits) : Nat := index.activeWidth - 1

/-- The lower address group contains half of the actual source digit. -/
def lowWidth (index : WindowIndex totalBits) : Nat := index.activeWidth / 2

/-- The upper address group excludes the independent enable. -/
def highRemaining (index : WindowIndex totalBits) : Nat := index.lowerWidth - index.lowWidth

/-- First physical source position in the high-to-low encoded exponent word. -/
def start (index : WindowIndex totalBits) : Nat :=
  totalBits - 16 * index.logical.val - index.activeWidth

/-- Actual logical row in the generator-then-inverse-target table bank. -/
def row (index : WindowIndex totalBits) : Fin (windowCount totalBits + windowCount totalBits) :=
  if index.stream.val = 0 then index.logical.castAdd (windowCount totalBits)
  else index.logical.natAdd (windowCount totalBits)

/-- The one-bit tail requires an enable-only implementation with no address groups. -/
def singleBit (index : WindowIndex totalBits) : Prop := index.activeWidth = 1

instance (index : WindowIndex totalBits) : Decidable index.singleBit :=
  inferInstanceAs (Decidable (index.activeWidth = 1))

/-- Every selected logical digit contains at least its independent enable. -/
lemma activeWidth_positive (index : WindowIndex totalBits) : 0 < index.activeWidth :=
  Chronology.activeWidth_positive (by decide) index.logical

/-- The configured digit capacity bounds every actual tail. -/
lemma activeWidth_bound (index : WindowIndex totalBits) : index.activeWidth ≤ 16 :=
  Chronology.activeWidth_le _ _ _

/-- Actual address width stays within the common table capacity. -/
lemma lowerWidth_bound (index : WindowIndex totalBits) : index.lowerWidth ≤ 15 := by
  have bound := index.activeWidth_bound
  unfold lowerWidth
  omega

/-- The two actual address groups partition exactly the address bits. -/
lemma addressWidth (index : WindowIndex totalBits) :
    index.highRemaining + index.lowWidth = index.lowerWidth := by
  have positive := index.activeWidth_positive
  unfold highRemaining lowWidth lowerWidth
  omega

/-- Both address groups jointly stay within the common table capacity. -/
lemma addressBound (index : WindowIndex totalBits) :
    index.highRemaining + index.lowWidth ≤ 15 :=
  index.addressWidth.le.trans index.lowerWidth_bound

/-- Every actual low address group fits the common eight-bit bank. -/
lemma lowBound (index : WindowIndex totalBits) : index.lowWidth ≤ 8 := by
  have bound := index.activeWidth_bound
  unfold lowWidth
  omega

/-- The common table-bank capacity is derived from the low address bit bound. -/
lemma lowCapacity (index : WindowIndex totalBits) : 2 ^ index.lowWidth ≤ 2 ^ 8 :=
  Nat.pow_le_pow_right Nat.zero_lt_two index.lowBound

/-- The actual high-to-low source slice stays inside its complete exponent word. -/
lemma within (index : WindowIndex totalBits) :
    index.start + (index.lowerWidth + 1) ≤ totalBits := by
  have positive := index.activeWidth_positive
  have remaining : index.activeWidth ≤ totalBits - 16 * index.logical.val :=
    Nat.min_le_right _ _
  unfold start lowerWidth
  omega

/-- All full digits have the original sixteen active source bits. -/
lemma activeWidth_full (index : WindowIndex totalBits) (complete : index.full) :
    index.activeWidth = 16 := Chronology.activeWidth_full complete

/-- A one-bit digit has neither a low nor a high address group. -/
lemma singleBit_widths (index : WindowIndex totalBits) (single : index.singleBit) :
    index.lowerWidth = 0 ∧ index.lowWidth = 0 ∧ index.highRemaining = 0 := by
  change index.activeWidth = 1 at single
  simp only [lowerWidth, lowWidth, highRemaining, single]
  decide

end WindowIndex

/-- Generator stream precedes inverse-target stream, and both execute high digits first. -/
def chronologicalIndex (totalBits : Nat)
    (position : Fin (windowCount totalBits + windowCount totalBits)) : WindowIndex totalBits :=
  match (finSumFinEquiv : Fin (windowCount totalBits) ⊕ Fin (windowCount totalBits) ≃
      Fin (windowCount totalBits + windowCount totalBits)).symm position with
  | .inl index => ⟨0, index.rev⟩
  | .inr index => ⟨1, index.rev⟩

/-- The first chronological stream is the reversed logical generator stream. -/
lemma chronologicalIndex_first (totalBits : Nat) (position : Fin (windowCount totalBits)) :
    chronologicalIndex totalBits (position.castAdd (windowCount totalBits)) =
      ⟨0, position.rev⟩ := by
  simp only [chronologicalIndex, finSumFinEquiv_symm_apply_castAdd]

/-- The second chronological stream is the reversed logical inverse-target stream. -/
lemma chronologicalIndex_second (totalBits : Nat) (position : Fin (windowCount totalBits)) :
    chronologicalIndex totalBits (position.natAdd (windowCount totalBits)) = ⟨1, position.rev⟩ := by
  simp only [chronologicalIndex, finSumFinEquiv_symm_apply_natAdd]

/-- Every actual requested row equals the common paired chronological permutation. -/
lemma chronologicalIndex_row (totalBits : Nat)
    (position : Fin (windowCount totalBits + windowCount totalBits)) :
    (chronologicalIndex totalBits position).row =
      Chronology.paired (windowCount totalBits) position := by
  refine Fin.addCases (m := windowCount totalBits) (n := windowCount totalBits)
    (fun index => ?_) (fun index => ?_) position
  · rw [chronologicalIndex_first, Chronology.paired_first]
    rfl
  · rw [chronologicalIndex_second, Chronology.paired_second]
    rfl

/-- The stored schedule contains each actual chronological position exactly once. -/
def schedule (totalBits : Nat) : List (WindowIndex totalBits) :=
  (List.finRange (windowCount totalBits + windowCount totalBits)).map (chronologicalIndex totalBits)

/-- Schedule size follows the actual digit count, including the possible high tail. -/
lemma schedule_length (totalBits : Nat) :
    (schedule totalBits).length = windowCount totalBits + windowCount totalBits := by
  simp only [schedule, List.length_map, List.length_finRange]

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling
