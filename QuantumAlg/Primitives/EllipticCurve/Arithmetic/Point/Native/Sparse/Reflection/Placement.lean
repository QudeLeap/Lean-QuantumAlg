/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Reflection.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Components.Encoded.BitGates.WirePlacement.Subsystem

/-!
# The real point word and original two pivot bits, with every other system retained

The injection selects only a chosen field-width payload, reduction and latch.
Its complement contains all high capacity bits, complete other words, original
N/control/work flags, the digit-enable bit, and the original lowering bit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
namespace SparseReflection.Physical
noncomputable section

open EncodedBit BinaryLabelEncoding
open QuantumAlg.MAU.Addition

private def positions (width : Nat) :
    Fin (1 + (width + 1)) ≃ (Fin 1 ⊕ (Fin width ⊕ Fin 1)) :=
  (finSumFinEquiv (m := 1) (n := width + 1)).symm.trans
    (Equiv.sumCongr (Equiv.refl (Fin 1)) (finSumFinEquiv (m := width) (n := 1)).symm)

private def pick {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    (Fin 1 ⊕ (Fin width ⊕ Fin 1)) → Fin (Frame.encoding capacity).width :=
  Sum.elim (fun _ => (arithmeticFlag capacity 0).wire)
    (Sum.elim (fun index => (port.fieldBit within index.rev).wire)
      (fun _ => (arithmeticFlag capacity 1).wire))

private lemma flags_ne (capacity : Nat) :
    (arithmeticFlag capacity 0).wire ≠ (arithmeticFlag capacity 1).wire := by
  intro same
  exact (by decide : (0 : Fin 3) ≠ 1) (arithmeticFlag_injective capacity same)

private lemma pick_injective {width capacity : Nat} (within : width ≤ capacity)
    (port : WordPort) : Function.Injective (pick within port) := by
  have words : Function.Injective
      (fun index : Fin width => (port.fieldBit within index.rev).wire) := by
    intro first second same
    exact Fin.rev_inj.mp (WordPort.fieldBit_index_injective within port same)
  have single : Function.Injective
      (fun _ : Fin 1 => (arithmeticFlag capacity 1).wire) :=
    fun _ _ _ => Subsingleton.elim _ _
  have tail := words.sumElim single (by
    intro index _
    exact WordPort.fieldBit_flag_disjoint within port index.rev 1)
  exact (show Function.Injective
    (fun _ : Fin 1 => (arithmeticFlag capacity 0).wire) from
      fun _ _ _ => Subsingleton.elim _ _).sumElim tail (by
    intro _ other
    cases other with
    | inl index => exact (WordPort.fieldBit_flag_disjoint within port index.rev 0).symm
    | inr _ => exact flags_ne capacity)

/-- Existing physical coordinates, independent of any quantum value or clean-state premise. -/
def subsystem {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    WireSubsystem (Gidney.encoding width) (Frame.encoding capacity) where
  wires :=
    { toFun := fun index => pick within port (positions width index)
      inj' := (pick_injective within port).comp (positions width).injective }

private lemma bool_total : Function.Surjective BinaryLabelEncoding.bool.encode := by
  intro label
  obtain ⟨value, rfl⟩ := finTwoEquiv.symm.surjective label
  refine ⟨value, ?_⟩
  cases value <;> rfl

lemma source_total (width : Nat) : Function.Surjective (Gidney.encoding width).encode :=
  MAU.Inversion.SharedEEA.Scanned.product_total _ _ bool_total
    (MAU.Inversion.SharedEEA.Scanned.product_total _ _
      (fun label => ⟨label, rfl⟩) bool_total)

abbrev Rest {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :=
  Fin (2 ^ (subsystem within port).complementWidth)

def restEncoding {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    BinaryLabelEncoding (Rest within port) :=
  .finIdentity (subsystem within port).complementWidth

/-- Complete semantic grouping and physical wire map are the same existing injection. -/
def layout {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :=
  (subsystem within port).full (source_total width) (Frame.encoding_surjective capacity)

lemma subsystem_flag {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    (subsystem within port).wires (Gidney.flagBit width).wire =
      (arithmeticFlag capacity 0).wire := by
  change pick within port (positions width (Fin.castAdd (width + 1) (0 : Fin 1))) = _
  simp only [positions, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
    Equiv.sumCongr_apply, Sum.map_inl, pick, Sum.elim_inl]

lemma subsystem_helper {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    (subsystem within port).wires (Gidney.helperBit width).wire =
      (arithmeticFlag capacity 1).wire := by
  change pick within port
    (positions width (Fin.natAdd 1 (Fin.natAdd width (0 : Fin 1)))) = _
  simp only [positions, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, pick, Sum.elim_inr]

lemma subsystem_word {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (index : Fin width) :
    (subsystem within port).wires (Gidney.wordBit width index).wire =
      (port.fieldBit within index).wire := by
  have same : (Gidney.wordBit width index).wire =
      Fin.natAdd 1 (Fin.castAdd 1 index.rev) := by
    apply Fin.ext
    change 1 + (width - 1 - index.val) = 1 + index.rev.val
    rw [Fin.val_rev]
    omega
  rw [same]
  change pick within port (positions width _) = _
  simp only [positions, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
    Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_symm_apply_castAdd,
    pick, Sum.elim_inr, Sum.elim_inl, Fin.rev_rev]

/-- The actual grouped target word is the selected low field word, even on dirty binary inputs. -/
lemma grouping_word {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (state : Frame.Raw capacity) :
    ((layout within port).grouping state).1.2.1 = port.fieldValue width state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have read := (subsystem within port).full_source_read (source_total width)
    (Frame.encoding_surjective capacity) (Gidney.wordBit width index)
    (port.fieldBit within index) (subsystem_word within port index) state
  exact (Gidney.gidneyWordBit_get width index _).symm.trans
    (read.trans (WordPort.fieldBit_get within port index state))

/-- The real E bit is outside both borrowed pivot bits and every selected field wire. -/
lemma enable_outside {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (positive : 0 < capacity) :
    (Call.Phase.Enable.flag capacity positive).wire ∉ Set.range (subsystem within port).wires := by
  rintro ⟨index, same⟩
  change pick within port (positions width index) = _ at same
  generalize positions width index = selected at same
  rcases selected with _ | (word | _)
  · exact Call.Phase.Enable.arithmeticFlag_ne capacity positive 0 same.symm
  · exact Call.Phase.Enable.word_ne capacity positive port
      (Frame.Field.index within word.rev) same.symm
  · exact Call.Phase.Enable.arithmeticFlag_ne capacity positive 1 same.symm

/-- Original lowering is a third, distinct dirty bit; it is not either pivot helper. -/
lemma lowering_outside {width capacity : Nat} (within : width ≤ capacity) (port : WordPort) :
    (arithmeticFlag capacity 2).wire ∉ Set.range (subsystem within port).wires := by
  rintro ⟨index, same⟩
  change pick within port (positions width index) = _ at same
  generalize positions width index = selected at same
  rcases selected with _ | (word | _)
  · exact (by decide : (0 : Fin 3) ≠ 2) (arithmeticFlag_injective capacity same)
  · exact WordPort.fieldBit_flag_disjoint within port word.rev 2 same
  · exact (by decide : (1 : Fin 3) ≠ 2) (arithmeticFlag_injective capacity same)

/-- Read an actual unselected bit through the full retained complement. -/
def retained {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within port).wires) :
    EncodedBit (restEncoding within port) :=
  finIdentityBit (subsystem within port).complementWidth
    (Fintype.equivFin (subsystem within port).Complement ⟨observed.wire, outside⟩)

lemma retained_get {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within port).wires)
    (state : Frame.Raw capacity) :
    (retained within port observed outside).get ((layout within port).grouping state).2 =
      observed.get state :=
  (subsystem within port).full_complement_read (source_total width)
    (Frame.encoding_surjective capacity) observed outside state

lemma retained_ne {width capacity : Nat} (within : width ≤ capacity) (port : WordPort)
    (first second : EncodedBit (Frame.encoding capacity))
    (firstOutside : first.wire ∉ Set.range (subsystem within port).wires)
    (secondOutside : second.wire ∉ Set.range (subsystem within port).wires)
    (different : first.wire ≠ second.wire) :
    (retained within port first firstOutside).wire ≠
      (retained within port second secondOutside).wire := by
  intro same
  apply different
  have indices :
      Fintype.equivFin (subsystem within port).Complement ⟨first.wire, firstOutside⟩ =
        Fintype.equivFin (subsystem within port).Complement ⟨second.wire, secondOutside⟩ := same
  exact congrArg Subtype.val
    ((Fintype.equivFin (subsystem within port).Complement).injective indices)

end
end SparseReflection.Physical
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Native
