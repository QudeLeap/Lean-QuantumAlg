/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports.Field
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem
import all QuantumAlg.Components.Encoded.BitGates.BitEquality
import Mathlib.Data.Sum.Basic

/-!
# Actual three-field arithmetic placement inside three complete capacity words

The arithmetic prefix selects three field-width words and the same three
existing pool flags. Every high capacity bit of all three physical words,
all tails, finite history and remaining flags/pool remain in the complete
retained complement. This is geometry, independent of the sparse or runtime
arithmetic kernel. Extra backend workspace must be supplied and charged by
the enclosing actual bank; no cleanliness premise creates a physical word.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point

noncomputable section

open QuantumAlg.EncodedBit BinaryLabelEncoding

/-- Three different actual word roles, independent of field width and physical capacity. -/
structure PortAssignment where
  /-- The actual source operand port. -/
  source : WordPort
  /-- The actual target accumulator port. -/
  target : WordPort
  /-- The actual retained multiplier port. -/
  multiplier : WordPort
  /-- Source and target have disjoint physical payload systems. -/
  source_target : source ≠ target
  /-- Source and multiplier have disjoint physical payload systems. -/
  source_multiplier : source ≠ multiplier
  /-- Target and multiplier have disjoint physical payload systems. -/
  target_multiplier : target ≠ multiplier

namespace Placement

/-- A numerical field word; the physical frame still has its independently supplied capacity. -/
abbrev Word (fieldWidth : Nat) := Fin (2 ^ fieldWidth)

/-- Two arithmetic operands with the original reduction, latch and lowering flags. -/
abbrev Core (fieldWidth : Nat) := ((Word fieldWidth × Word fieldWidth) × Bool) × (Bool × Bool)

/-- The exact original operand/three-flag binary order, without importing an arithmetic backend. -/
def coreEncoding (fieldWidth : Nat) : BinaryLabelEncoding (Core fieldWidth) :=
  .prod (.prod (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool)
    (.prod .bool .bool)

/-- The selected arithmetic core followed by the third field-width multiplier. -/
def prefixEncoding (fieldWidth : Nat) : BinaryLabelEncoding (Core fieldWidth × Word fieldWidth) :=
  .prod (coreEncoding fieldWidth) (.finIdentity fieldWidth)

private abbrev Picks (fieldWidth : Nat) :=
  ((Fin fieldWidth ⊕ Fin fieldWidth) ⊕ Fin 3) ⊕ Fin fieldWidth

private def groupedPicks (wordWidth flags : Nat) :
    Fin ((wordWidth + wordWidth + flags) + wordWidth) ≃
      ((Fin wordWidth ⊕ Fin wordWidth) ⊕ Fin flags) ⊕ Fin wordWidth :=
  (finSumFinEquiv (m := wordWidth + wordWidth + flags) (n := wordWidth)).symm.trans
    (Equiv.sumCongr
      ((finSumFinEquiv (m := wordWidth + wordWidth) (n := flags)).symm.trans
        (Equiv.sumCongr (finSumFinEquiv (m := wordWidth) (n := wordWidth)).symm
          (Equiv.refl (Fin flags)))) (Equiv.refl (Fin wordWidth)))

private lemma groupedPicks_source (wordWidth flags : Nat) (index : Fin wordWidth) :
    groupedPicks wordWidth flags
        (Fin.castAdd wordWidth (Fin.castAdd flags (Fin.castAdd wordWidth index))) =
      Sum.inl (Sum.inl (Sum.inl index)) := by
  simp only [groupedPicks, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl]

private lemma groupedPicks_target (wordWidth flags : Nat) (index : Fin wordWidth) :
    groupedPicks wordWidth flags
        (Fin.castAdd wordWidth (Fin.castAdd flags (Fin.natAdd wordWidth index))) =
      Sum.inl (Sum.inl (Sum.inr index)) := by
  simp only [groupedPicks, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl]

private lemma groupedPicks_flag (wordWidth flags : Nat) (index : Fin flags) :
    groupedPicks wordWidth flags
        (Fin.castAdd wordWidth (Fin.natAdd (wordWidth + wordWidth) index)) =
      Sum.inl (Sum.inr index) := by
  simp only [groupedPicks, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
    Equiv.refl_apply]

private lemma groupedPicks_multiplier (wordWidth flags : Nat) (index : Fin wordWidth) :
    groupedPicks wordWidth flags (Fin.natAdd (wordWidth + wordWidth + flags) index) =
      Sum.inr index := by
  simp only [groupedPicks, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]

private def prefixPicks (fieldWidth : Nat) :
    Fin (prefixEncoding fieldWidth).width ≃ Picks fieldWidth := groupedPicks fieldWidth 3

private def pickPosition {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : Picks fieldWidth → Fin (Frame.encoding capacity).width :=
  Sum.elim
    (Sum.elim
      (Sum.elim (fun index => (ports.source.fieldBit within index.rev).wire)
        (fun index => (ports.target.fieldBit within index.rev).wire))
      (fun flag => (arithmeticFlag capacity flag).wire))
    (fun index => (ports.multiplier.fieldBit within index.rev).wire)

private lemma word_reverse_injective {fieldWidth capacity : Nat}
    (within : fieldWidth ≤ capacity) (port : WordPort) :
    Function.Injective (fun index : Fin fieldWidth => (port.fieldBit within index.rev).wire) := by
  intro left right same
  exact Fin.rev_inj.mp (WordPort.fieldBit_index_injective within port same)

private lemma pickPosition_injective {fieldWidth capacity : Nat}
    (within : fieldWidth ≤ capacity) (ports : PortAssignment) :
    Function.Injective (pickPosition within ports) := by
  have words := (word_reverse_injective within ports.source).sumElim
    (word_reverse_injective within ports.target)
    (fun first second => WordPort.fieldBit_ports_disjoint within ports.source ports.target
      ports.source_target first.rev second.rev)
  have flags := words.sumElim (arithmeticFlag_injective capacity) (by
    intro selected flag
    cases selected with
    | inl index => exact WordPort.fieldBit_flag_disjoint within ports.source index.rev flag
    | inr index => exact WordPort.fieldBit_flag_disjoint within ports.target index.rev flag)
  exact flags.sumElim (word_reverse_injective within ports.multiplier) (by
    intro selected index
    rcases selected with (first | second) | flag
    · exact WordPort.fieldBit_ports_disjoint within ports.source ports.multiplier
        ports.source_multiplier first.rev index.rev
    · exact WordPort.fieldBit_ports_disjoint within ports.target ports.multiplier
        ports.target_multiplier second.rev index.rev
    · exact (WordPort.fieldBit_flag_disjoint within ports.multiplier index.rev flag).symm)

/-- Select only existing physical field/flag positions, with the original ordered word roles. -/
def subsystem {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : WireSubsystem (prefixEncoding fieldWidth) (Frame.encoding capacity)
    where
  wires :=
    { toFun := fun index => pickPosition within ports (prefixPicks fieldWidth index)
      inj' := (pickPosition_injective within ports).comp (prefixPicks fieldWidth).injective }

/-- The complete existing complement includes every high bit, tail and finite history field. -/
abbrev Rest {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) := Fin (2 ^ (subsystem within ports).complementWidth)

/-- Binary encoding of that actual retained complement. -/
def restEncoding {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : BinaryLabelEncoding (Rest within ports) :=
  .finIdentity (subsystem within ports).complementWidth

/-- Arithmetic data re-associates the multiplier and complement without changing physical order. -/
abbrev Data {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) := Core fieldWidth × (Word fieldWidth × Rest within ports)

/-- Backend-neutral two-operand/flags/multiplier/complement encoding on the same actual frame. -/
def arithmeticEncoding {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : BinaryLabelEncoding (Data within ports) :=
  .prod (coreEncoding fieldWidth) (.prod (.finIdentity fieldWidth) (restEncoding within ports))

private lemma bool_total : Function.Surjective BinaryLabelEncoding.bool.encode := by
  intro label
  obtain ⟨value, rfl⟩ := finTwoEquiv.symm.surjective label
  refine ⟨value, ?_⟩
  cases value <;> rfl

private lemma core_total (fieldWidth : Nat) :
    Function.Surjective (coreEncoding fieldWidth).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _
      (MAU.Inversion.SharedEEA.Scanned.product_total _ _
        (fun label => ⟨label, rfl⟩) (fun label => ⟨label, rfl⟩)) bool_total)
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _ bool_total bool_total)

private lemma arithmetic_total {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : Function.Surjective (arithmeticEncoding within ports).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _ (core_total fieldWidth)
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _
      (fun label => ⟨label, rfl⟩) (fun label => ⟨label, rfl⟩))

private def completeWires {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) :
    Fin (arithmeticEncoding within ports).width ≃ Fin (Frame.encoding capacity).width :=
  (finCongr (Nat.add_assoc (fieldWidth + fieldWidth + 3) fieldWidth
    (subsystem within ports).complementWidth).symm).trans
      (subsystem within ports).completedWires

/-- Native locations and the full semantic grouping come from this same actual wire equivalence. -/
def layout {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : FullPlacement (arithmeticEncoding within ports)
      (Frame.encoding capacity) :=
  FullPlacement.ofWires _ _ (arithmetic_total within ports)
    (Frame.encoding_surjective capacity) (completeWires within ports)

lemma prefix_width (fieldWidth : Nat) : (prefixEncoding fieldWidth).width = 3 * fieldWidth + 3 := by
  change (fieldWidth + fieldWidth + 3) + fieldWidth = _
  omega

lemma complement_width {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : (subsystem within ports).complementWidth =
      3 * (capacity - fieldWidth) + 6 * capacity.size + 14 := by
  have sizes := Fintype.card_congr (subsystem within ports).completedWires
  simp only [Fintype.card_fin] at sizes
  change (prefixEncoding fieldWidth).width + (subsystem within ports).complementWidth =
    (Frame.encoding capacity).width at sizes
  rw [prefix_width, Frame.encoding_width] at sizes
  omega

end Placement

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point
