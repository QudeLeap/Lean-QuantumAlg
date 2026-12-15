/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.TTK.Placement.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Ports
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem.Gates

/-! # Both complete payloads of the sparse point reflection -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseReflection.Fast

noncomputable section

open EncodedBit MAU.Addition

variable (w : Nat)

private def word (port : WordPort) : EncodedBit.Word (Frame.encoding w) w :=
  ⟨fun i => port.bit w i.rev⟩

private lemma word_distinct (port : WordPort) :
    Function.Injective (fun i => ((word w port).bit i).wire) := by
  intro i j same
  exact Fin.rev_injective (WordPort.bit_index_injective w port same)

/-- The first payload temporarily holds the constant, the second is the reflection target. -/
def words : TTK.WordPlacement (Frame.encoding w) w where
  addend := word w .work1
  target := word w .work2
  addendDistinct := word_distinct w .work1
  targetDistinct := word_distinct w .work2
  separate := fun i j => WordPort.bit_ports_disjoint w .work1 .work2 (by decide) i.rev j.rev
  onto := Frame.encoding_surjective w

def subsystem := (words w).subsystem

private lemma source_onto : Function.Surjective (TTK.encoding w).encode :=
  TTK.WordPlacement.source_onto

def restEncoding := BinaryLabelEncoding.finIdentity (subsystem w).complementWidth

def layout := (subsystem w).full (source_onto w) (Frame.encoding_surjective w)

/-- A selected wire is a bit of one of the two words, including all spare high positions. -/
lemma selected {observed : EncodedBit (Frame.encoding w)}
    (inside : observed.wire ∈ Set.range (subsystem w).wires) :
    (∃ i, (WordPort.work1.bit w i).wire = observed.wire) ∨
    (∃ i, (WordPort.work2.bit w i).wire = observed.wire) := by
  obtain ⟨index, equal⟩ := inside
  obtain ⟨side, rfl⟩ := (finSumFinEquiv : Fin w ⊕ Fin w ≃ Fin (w + w)).surjective index
  cases side with
  | inl i =>
    exact .inl ⟨i.rev, (wordPairSubsystem_left (words w).addend (words w).target
      (words w).addendDistinct (words w).targetDistinct (words w).separate i).symm.trans equal⟩
  | inr i =>
    exact .inr ⟨i.rev, (wordPairSubsystem_right (words w).addend (words w).target
      (words w).addendDistinct (words w).targetDistinct (words w).separate i).symm.trans equal⟩

def saved (bit : EncodedBit (Frame.encoding w))
    (outside : bit.wire ∉ Set.range (subsystem w).wires) : EncodedBit (restEncoding w) :=
  BinaryLabelEncoding.finIdentityBit (subsystem w).complementWidth
    (Fintype.equivFin (subsystem w).Complement ⟨bit.wire, outside⟩)

lemma saved_get (bit : EncodedBit (Frame.encoding w))
    (outside : bit.wire ∉ Set.range (subsystem w).wires) (state : Frame.Raw w) :
    (saved w bit outside).get ((layout w).grouping state).2 = bit.get state :=
  (subsystem w).full_complement_read (source_onto w) (Frame.encoding_surjective w)
    bit outside state

lemma saved_ne (a b : EncodedBit (Frame.encoding w))
    (ha : a.wire ∉ Set.range (subsystem w).wires)
    (hb : b.wire ∉ Set.range (subsystem w).wires) (ne : a.wire ≠ b.wire) :
    (saved w a ha).wire ≠ (saved w b hb).wire := by
  intro same
  have h : (⟨a.wire, ha⟩ : (subsystem w).Complement) = ⟨b.wire, hb⟩ :=
    (Fintype.equivFin (subsystem w).Complement).injective same
  exact ne (congrArg Subtype.val h)

attribute [local irreducible] WireSubsystem.complementWidth

private lemma word_reads (port : WordPort) (state : Frame.Raw w) (i : Fin w) :
    ((word w port).bit i).get state =
      (BitVec.ofFin (port.value state)).getMsbD i.val := by
  change (port.bit w i.rev).get state = _
  rw [WordPort.bit_get]
  simp only [Fin.val_rev, BitVec.getMsbD_eq_getLsbD, i.isLt, decide_true, Bool.true_and,
    BitVec.getLsbD]
  change (port.value state).val.testBit (w - (i.val + 1)) =
    (port.value state).val.testBit (w - 1 - i.val)
  rw [Nat.sub_sub, Nat.add_comm]

lemma grouped_work1 (state : Frame.Raw w) :
    ((layout w).grouping state).1.1 = Frame.work1 state := by
  apply (words w).grouped_addend_fin_of_wires (restEncoding w) (layout w) _ state
    (Frame.work1 state) (word_reads w .work1 state)
  intro i
  have location := ((subsystem w).placeBit_wire (source_onto w) (Frame.encoding_surjective w)
    (TTK.WordPlacement.firstLens i)).trans
      (wordPairSubsystem_left (words w).addend (words w).target (words w).addendDistinct
        (words w).targetDistinct (words w).separate i)
  simpa only [WireSubsystem.placeBit, WireSubsystem.paddedBit, WireSubsystem.paddedEncoding,
    layout, restEncoding] using location

lemma grouped_work2 (state : Frame.Raw w) :
    ((layout w).grouping state).1.2 = Frame.work2 state := by
  apply (words w).grouped_target_fin_of_wires (restEncoding w) (layout w) _ state
    (Frame.work2 state) (word_reads w .work2 state)
  intro i
  have location := ((subsystem w).placeBit_wire (source_onto w) (Frame.encoding_surjective w)
    (TTK.WordPlacement.secondLens i)).trans
      (wordPairSubsystem_right (words w).addend (words w).target (words w).addendDistinct
        (words w).targetDistinct (words w).separate i)
  simpa only [WireSubsystem.placeBit, WireSubsystem.paddedBit, WireSubsystem.paddedEncoding,
    layout, restEncoding] using location

end
end SparseReflection.Fast
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
