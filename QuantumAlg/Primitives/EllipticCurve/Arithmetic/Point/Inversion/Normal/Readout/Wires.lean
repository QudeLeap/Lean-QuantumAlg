/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Frame
import all QuantumAlg.Primitives.MAU.Inversion.SharedEEA.Scanned.Controlled.Resident.WidthPlacement.Coordinates

/-! # Actual images of width-placed original resident wires -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal

namespace Readout.Wires

noncomputable section

open QuantumAlg EncodedBit
open MAU.Inversion MAU.Inversion.SharedEEA MAU.Inversion.SharedEEA.Scanned
open ControlledResidentWidthPlacement

private def metadataWires {small large : Nat} (within : small ≤ large) :
    Fin ((small.size + small.size) + (small.size + small.size) + 5) ↪
      Fin ((large.size + large.size) + (large.size + large.size) + 5) := by
  let length := binaryWord (Nat.size_le_size within)
  let pair := append length length
  let flags := append (append (Function.Embedding.refl (Fin 1))
    (Function.Embedding.refl (Fin 1)))
    (append (Function.Embedding.refl (Fin 1)) (Function.Embedding.refl (Fin 1)))
  exact append (append pair pair) (append flags (Function.Embedding.refl (Fin 1)))

private def registerWires {small large : Nat} (within : small ≤ large) :
    Fin (SharedEEA.encoding small).width ↪ Fin (SharedEEA.encoding large).width :=
  append (append (extendedWord within) (extendedWord within)) (metadataWires within)

private def poolWires {small large : Nat} (within : small ≤ large) :
    Fin (poolEncoding small).width ↪ Fin (poolEncoding large).width :=
  let address := binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1)
  append address (append address (Function.Embedding.refl (Fin 1)))

private def scannedWires {small large : Nat} (within : small ≤ large) :
    Fin (Scanned.encoding small).width ↪ Fin (Scanned.encoding large).width :=
  append (registerWires within) (poolWires within)

private def selectors : Fin 3 ↪ Fin 3 :=
  append (Function.Embedding.refl (Fin 1))
    (append (Function.Embedding.refl (Fin 1)) (Function.Embedding.refl (Fin 1)))

private lemma prefix_image {left right targetLeft targetRight : Nat}
    (first : Fin left ↪ Fin targetLeft) (second : Fin right ↪ Fin targetRight)
    (index : Fin (left + right)) (below : (append first second index).val < targetLeft) :
    ∃ original : Fin left, (first original).val = (append first second index).val := by
  revert below
  refine Fin.addCases (fun index => ?_) (fun index => ?_) index
  · intro _
    rw [append_left]
    exact ⟨index, rfl⟩
  · intro impossible
    rw [append_right] at impossible
    change targetLeft + (second index).val < targetLeft at impossible
    omega

private lemma suffix_image {left right targetLeft targetRight : Nat}
    (first : Fin left ↪ Fin targetLeft) (second : Fin right ↪ Fin targetRight)
    (index : Fin (left + right)) (above : targetLeft ≤ (append first second index).val) :
    ∃ original : Fin right,
      targetLeft + (second original).val = (append first second index).val := by
  revert above
  refine Fin.addCases (fun index => ?_) (fun index => ?_) index
  · intro impossible
    rw [append_left] at impossible
    change targetLeft ≤ (first index).val at impossible
    have bound := (first index).isLt
    omega
  · intro _
    rw [append_right]
    exact ⟨index, rfl⟩

private lemma scanned_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (before : (frameWires within index).val < (Scanned.encoding large).width) :
    ∃ original : Fin (Scanned.encoding small).width,
      (scannedWires within original).val = (frameWires within index).val := by
  obtain ⟨preSelectors, first⟩ := prefix_image
    (append (scannedWires within) (binaryWord within)) selectors index
    (by change (frameWires within index).val < _; omega)
  change (append (scannedWires within) (binaryWord within) preSelectors).val =
    (frameWires within index).val at first
  obtain ⟨scanned, second⟩ := prefix_image (scannedWires within) (binaryWord within)
    preSelectors (by rw [first]; exact before)
  exact ⟨scanned, second.trans first⟩

private lemma words_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (before : (frameWires within index).val < (large + 3) + (large + 3)) :
    ∃ original : Fin ((small + 3) + (small + 3)),
      (append (extendedWord within) (extendedWord within) original).val =
        (frameWires within index).val := by
  have registerWidth := SharedEEA.encoding_width large
  have scanWidth : (Scanned.encoding large).width =
      (SharedEEA.encoding large).width + (poolEncoding large).width := rfl
  obtain ⟨scanned, first⟩ := scanned_image within index (by omega)
  obtain ⟨registers, second⟩ := prefix_image (registerWires within) (poolWires within) scanned
    (by change (scannedWires within scanned).val < _; rw [first]; omega)
  change (registerWires within registers).val = (scannedWires within scanned).val at second
  obtain ⟨words, third⟩ := prefix_image
    (append (extendedWord within) (extendedWord within)) (metadataWires within) registers
    (by change (registerWires within registers).val < _; rw [second, first]; exact before)
  change (append (extendedWord within) (extendedWord within) words).val =
    (registerWires within registers).val at third
  exact ⟨words, third.trans (second.trans first)⟩

/-- A mapped first payload system really originates in that same original first word. -/
lemma first_word_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (before : (frameWires within index).val < large + 3) :
    ∃ original : Fin (small + 3),
      (extendedWord within original).val = (frameWires within index).val := by
  obtain ⟨words, first⟩ := words_image within index (by omega)
  obtain ⟨word, second⟩ := prefix_image (extendedWord within) (extendedWord within) words
    (by rw [first]; exact before)
  exact ⟨word, second.trans first⟩

/-- A mapped second payload system has its original whole second-word source offset. -/
lemma second_word_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (afterFirst : large + 3 ≤ (frameWires within index).val)
    (before : (frameWires within index).val < (large + 3) + (large + 3)) :
    ∃ original : Fin (small + 3),
      (large + 3) + (extendedWord within original).val = (frameWires within index).val := by
  obtain ⟨words, first⟩ := words_image within index before
  obtain ⟨word, second⟩ := suffix_image (extendedWord within) (extendedWord within) words
    (by rw [first]; exact afterFirst)
  exact ⟨word, second.trans first⟩

private lemma padding_lower {small large : Nat} (within : small ≤ large)
    (index : Fin (small + 3)) (padding : ¬index.val < small) :
    large ≤ (extendedWord within index).val := by
  change large ≤ ((extendedWord within).toFun index).val
  simp only [extendedWord, dite_eq_right padding]
  omega

/-- High first payload bits are outside the actual full EEA subsystem, including all its pads. -/
lemma first_high_outside {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin capacity) (above : small ≤ index.val) :
    (Frame.work1Bit capacity index).wire ∉ Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  change (frameWires within original).val = index.val at position
  obtain ⟨source, mapped⟩ := first_word_image within original (by rw [position]; omega)
  have selected : (extendedWord within source).val = index.val := mapped.trans position
  by_cases payload : source.val < small
  · have place : (extendedWord within source).val = source.val :=
      extendedWord_payload within ⟨source.val, payload⟩
    omega
  · have place := padding_lower within source payload
    have bound := index.isLt
    omega

/-- High second payload systems are separately outside, retaining their real first-word offset. -/
lemma second_high_outside {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin capacity) (above : small ≤ index.val) :
    (Frame.work2Bit capacity index).wire ∉ Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  change (frameWires within original).val = capacity + 3 + index.val at position
  obtain ⟨source, mapped⟩ := second_word_image within original
    (by rw [position]; omega) (by rw [position]; have bound := index.isLt; omega)
  have numeric := mapped.trans position
  have selected : (extendedWord within source).val = index.val := Nat.add_left_cancel numeric
  by_cases payload : source.val < small
  · have place : (extendedWord within source).val = source.val :=
      extendedWord_payload within ⟨source.val, payload⟩
    omega
  · have place := padding_lower within source payload
    have bound := index.isLt
    omega

private lemma numerator_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (afterScan : (Scanned.encoding large).width ≤ (frameWires within index).val)
    (before : (frameWires within index).val < (Scanned.encoding large).width + large) :
    ∃ original : Fin small,
      (Scanned.encoding large).width + (binaryWord within original).val =
        (frameWires within index).val := by
  obtain ⟨preSelectors, first⟩ := prefix_image
    (append (scannedWires within) (binaryWord within)) selectors index
    (by change (frameWires within index).val < _; exact before)
  change (append (scannedWires within) (binaryWord within) preSelectors).val =
    (frameWires within index).val at first
  obtain ⟨word, second⟩ := suffix_image (scannedWires within) (binaryWord within) preSelectors
    (by rw [first]; exact afterScan)
  exact ⟨word, second.trans first⟩

/-- A high numerical Y system is outside even for an arbitrary complete incoming Y value. -/
lemma numerator_high_outside {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin capacity) (above : small ≤ index.val) :
    (Frame.numeratorBit capacity index).wire ∉ Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  change (frameWires within original).val = (Frame.numeratorBit capacity index).wire.val
    at position
  rw [Frame.numeratorBit_wire] at position
  obtain ⟨source, mapped⟩ := numerator_image within original
    (by rw [position]; omega) (by rw [position]; have bound := index.isLt; omega)
  have numeric := mapped.trans position
  have value := binaryWord_value within source
  have bound := index.isLt
  omega

private lemma pool_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (afterRegisters : (SharedEEA.encoding large).width ≤ (frameWires within index).val)
    (before : (frameWires within index).val < (Scanned.encoding large).width) :
    ∃ original : Fin (poolEncoding small).width,
      (SharedEEA.encoding large).width + (poolWires within original).val =
        (frameWires within index).val := by
  obtain ⟨scanned, first⟩ := scanned_image within index before
  obtain ⟨pool, second⟩ := suffix_image (registerWires within) (poolWires within) scanned
    (by change _ ≤ (scannedWires within scanned).val; rw [first]; exact afterRegisters)
  change (SharedEEA.encoding large).width + (poolWires within pool).val =
    (scannedWires within scanned).val at second
  exact ⟨pool, second.trans first⟩

private lemma address_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (afterRegisters : (SharedEEA.encoding large).width ≤ (frameWires within index).val)
    (before : (frameWires within index).val <
      (SharedEEA.encoding large).width + (large.size + 1)) :
    ∃ original : Fin (small.size + 1),
      (SharedEEA.encoding large).width +
          (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) original).val =
        (frameWires within index).val := by
  have scanWidth : (Scanned.encoding large).width =
      (SharedEEA.encoding large).width + ((large.size + 1) + ((large.size + 1) + 1)) := rfl
  obtain ⟨pool, first⟩ := pool_image within index afterRegisters (by omega)
  obtain ⟨word, second⟩ := prefix_image
    (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1))
    (append (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1))
      (Function.Embedding.refl (Fin 1))) pool
    (by change (poolWires within pool).val < _; omega)
  change (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) word).val =
    (poolWires within pool).val at second
  exact ⟨word, (congrArg ((SharedEEA.encoding large).width + ·) second).trans first⟩

private lemma pool_prefix_image {small large : Nat} (within : small ≤ large)
    (pool : Fin (poolEncoding small).width)
    (afterAddress : large.size + 1 ≤ (poolWires within pool).val)
    (before : (poolWires within pool).val < (large.size + 1) + (large.size + 1)) :
    ∃ original : Fin (small.size + 1),
      (large.size + 1) +
          (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) original).val =
        (poolWires within pool).val := by
  obtain ⟨right, second⟩ := suffix_image
    (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1))
    (append (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1))
      (Function.Embedding.refl (Fin 1))) pool
    (by change _ ≤ (poolWires within pool).val; exact afterAddress)
  change (large.size + 1) +
      (append (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1))
        (Function.Embedding.refl (Fin 1)) right).val = (poolWires within pool).val at second
  obtain ⟨word, third⟩ := prefix_image
    (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1))
    (Function.Embedding.refl (Fin 1)) right (by omega)
  refine ⟨word, ?_⟩
  omega

private lemma prefix_pool_image {small large : Nat} (within : small ≤ large)
    (index : Fin (ControlledResidentFrame.encoding small).width)
    (afterAddress : (SharedEEA.encoding large).width + (large.size + 1) ≤
      (frameWires within index).val)
    (before : (frameWires within index).val <
      (SharedEEA.encoding large).width + (large.size + 1) + (large.size + 1)) :
    ∃ original : Fin (small.size + 1),
      (SharedEEA.encoding large).width + (large.size + 1) +
          (binaryWord (Nat.add_le_add_right (Nat.size_le_size within) 1) original).val =
        (frameWires within index).val := by
  have scanWidth : (Scanned.encoding large).width =
      (SharedEEA.encoding large).width + ((large.size + 1) + ((large.size + 1) + 1)) := rfl
  obtain ⟨pool, first⟩ := pool_image within index (by omega) (by omega)
  obtain ⟨word, second⟩ := pool_prefix_image within pool (by omega) (by omega)
  exact ⟨word, by omega⟩

/-- An address bit before the actual selected suffix belongs to the retained complement. -/
lemma address_outside {small capacity : Nat} (within : small ≤ capacity)
    (index : Fin (NumberTheory.SharedEEA.ScanMetadata.addressWidth capacity))
    (before : index.val < capacity.size - small.size) :
    (Frame.scanBit capacity (Scanned.addressBit capacity index)).wire ∉
      Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  rw [Frame.scanBit_wire, Scanned.addressBit_wire] at position
  change (frameWires within original).val =
    (SharedEEA.encoding capacity).width + index.val at position
  have bound : index.val < capacity.size + 1 := index.isLt
  obtain ⟨source, mapped⟩ := address_image within original (by omega) (by omega)
  have numeric := mapped.trans position
  have value := binaryWord_value (Nat.add_le_add_right (Nat.size_le_size within) 1) source
  omega

/-- The first capacity address bit is unselected across a genuine metadata size gap. -/
lemma reduction_outside {small capacity : Nat} (within : small ≤ capacity)
    (gap : small.size < capacity.size) :
    (Frame.reductionBit capacity).wire ∉ Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  change (frameWires within original).val = (SharedEEA.encoding capacity).width + 0 at position
  obtain ⟨source, mapped⟩ := address_image within original (by omega) (by omega)
  have numeric := mapped.trans position
  have value := binaryWord_value (Nat.add_le_add_right (Nat.size_le_size within) 1) source
  omega

/-- The first capacity prefix bit is separately unselected across that same actual size gap. -/
lemma latch_outside {small capacity : Nat} (within : small ≤ capacity)
    (gap : small.size < capacity.size) :
    (Frame.latchBit capacity).wire ∉ Set.range (subsystem within).wires := by
  rintro ⟨original, same⟩
  have position := congrArg Fin.val same
  change (frameWires within original).val =
    (SharedEEA.encoding capacity).width + (capacity.size + 1) + 0 at position
  obtain ⟨source, mapped⟩ := prefix_pool_image within original (by omega) (by omega)
  have numeric := mapped.trans position
  have value := binaryWord_value (Nat.add_le_add_right (Nat.size_le_size within) 1) source
  omega

end

end Readout.Wires

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Inversion.Normal
