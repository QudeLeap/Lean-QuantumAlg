/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import all QuantumAlg.Util.Nat.FixedWidth
import Mathlib.Tactic.FinCases

/-!
# Actual three-field numerical and flag readouts from the complete placement

All equations hold on arbitrary capacity labels. Only the selected field bits
are interpreted as arithmetic words. In particular, their higher physical
capacity bits remain in the retained complement and are not inferred zero.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Placement

noncomputable section

open QuantumAlg.EncodedBit BinaryLabelEncoding

private lemma completeWires_apply {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (wire : Fin (arithmeticEncoding within ports).width)
    (completed : Fin (subsystem within ports).paddedEncoding.width)
    (same : wire.val = completed.val) :
    completeWires within ports wire = (subsystem within ports).completedWires completed := by
  have indices : (finCongr (Nat.add_assoc (fieldWidth + fieldWidth + 3) fieldWidth
      (subsystem within ports).complementWidth).symm) wire = completed := Fin.ext same
  exact congrArg (subsystem within ports).completedWires indices

private lemma prefixPicks_source (fieldWidth : Nat) (index : Fin fieldWidth) :
    prefixPicks fieldWidth
        (Fin.castAdd fieldWidth (Fin.castAdd 3 (Fin.castAdd fieldWidth index))) =
      Sum.inl (Sum.inl (Sum.inl index)) := groupedPicks_source fieldWidth 3 index

private lemma prefixPicks_target (fieldWidth : Nat) (index : Fin fieldWidth) :
    prefixPicks fieldWidth
        (Fin.castAdd fieldWidth (Fin.castAdd 3 (Fin.natAdd fieldWidth index))) =
      Sum.inl (Sum.inl (Sum.inr index)) := groupedPicks_target fieldWidth 3 index

private lemma prefixPicks_flag (fieldWidth : Nat) (index : Fin 3) :
    prefixPicks fieldWidth
        (Fin.castAdd fieldWidth (Fin.natAdd (fieldWidth + fieldWidth) index)) =
      Sum.inl (Sum.inr index) := groupedPicks_flag fieldWidth 3 index

private lemma prefixPicks_multiplier (fieldWidth : Nat) (index : Fin fieldWidth) :
    prefixPicks fieldWidth (Fin.natAdd (fieldWidth + fieldWidth + 3) index) =
      Sum.inr index := groupedPicks_multiplier fieldWidth 3 index

/-- The same numerical source bit on the fully grouped arithmetic frame. -/
def sourceBit {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) :
    EncodedBit (arithmeticEncoding within ports) :=
  prodLeftBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodLeftBit (.prod (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool)
      (.prod .bool .bool)
      (prodLeftBit (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool
        (prodLeftBit (.finIdentity fieldWidth) (.finIdentity fieldWidth)
          (finIdentityBit fieldWidth (WireAddress.littleEndianWire index)))))

/-- The same numerical accumulator bit on the fully grouped arithmetic frame. -/
def targetBit {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) :
    EncodedBit (arithmeticEncoding within ports) :=
  prodLeftBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodLeftBit (.prod (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool)
      (.prod .bool .bool)
      (prodLeftBit (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool
        (prodRightBit (.finIdentity fieldWidth) (.finIdentity fieldWidth)
          (finIdentityBit fieldWidth (WireAddress.littleEndianWire index)))))

/-- The original third numerical word follows the arithmetic core and precedes the whole rest. -/
def multiplierBit {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) :
    EncodedBit (arithmeticEncoding within ports) :=
  prodRightBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodLeftBit (.finIdentity fieldWidth) (restEncoding within ports)
      (finIdentityBit fieldWidth (WireAddress.littleEndianWire index)))

private lemma sourceBit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) (state : Data within ports) :
    (sourceBit within ports index).get state = state.1.1.1.1.val.testBit index.val := by
  change state.1.1.1.1.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

private lemma targetBit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) (state : Data within ports) :
    (targetBit within ports index).get state = state.1.1.1.2.val.testBit index.val := by
  change state.1.1.1.2.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

private lemma multiplierBit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) (state : Data within ports) :
    (multiplierBit within ports index).get state = state.2.1.val.testBit index.val := by
  change state.2.1.val.testBit
    (WireAddress.bitIndex (WireAddress.littleEndianWire index)).val = _
  rw [WireAddress.bitIndex_littleEndianWire]

private lemma completeWires_source {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) :
    completeWires within ports (sourceBit within ports index).wire =
      (ports.source.fieldBit within index).wire := by
  refine (completeWires_apply within ports _
    (Fin.castAdd (subsystem within ports).complementWidth
      (Fin.castAdd fieldWidth (Fin.castAdd 3 (Fin.castAdd fieldWidth index.rev)))) ?_).trans ?_
  · change fieldWidth - 1 - index.val = index.rev.val
    rw [Fin.val_rev]
    omega
  · erw [WireSubsystem.completedWires_source]
    change pickPosition within ports (prefixPicks fieldWidth _) = _
    erw [prefixPicks_source]
    simp only [pickPosition, Sum.elim_inl, Fin.rev_rev]

private lemma completeWires_target {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) :
    completeWires within ports (targetBit within ports index).wire =
      (ports.target.fieldBit within index).wire := by
  refine (completeWires_apply within ports _
    (Fin.castAdd (subsystem within ports).complementWidth
      (Fin.castAdd fieldWidth (Fin.castAdd 3 (Fin.natAdd fieldWidth index.rev)))) ?_).trans ?_
  · change fieldWidth + (fieldWidth - 1 - index.val) = fieldWidth + index.rev.val
    rw [Fin.val_rev]
    omega
  · erw [WireSubsystem.completedWires_source]
    change pickPosition within ports (prefixPicks fieldWidth _) = _
    erw [prefixPicks_target]
    simp only [pickPosition, Sum.elim_inl, Sum.elim_inr, Fin.rev_rev]

private lemma completeWires_multiplier {fieldWidth capacity : Nat}
    (within : fieldWidth ≤ capacity) (ports : PortAssignment) (index : Fin fieldWidth) :
    completeWires within ports (multiplierBit within ports index).wire =
      (ports.multiplier.fieldBit within index).wire := by
  refine (completeWires_apply within ports _
    (Fin.castAdd (subsystem within ports).complementWidth
      (Fin.natAdd (fieldWidth + fieldWidth + 3) index.rev)) ?_).trans ?_
  · change (fieldWidth + fieldWidth + 3) + (fieldWidth - 1 - index.val) =
      (fieldWidth + fieldWidth + 3) + index.rev.val
    rw [Fin.val_rev]
    omega
  · erw [WireSubsystem.completedWires_source]
    change pickPosition within ports (prefixPicks fieldWidth _) = _
    erw [prefixPicks_multiplier]
    simp only [pickPosition, Sum.elim_inr, Fin.rev_rev]

lemma source_bit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) (state : Frame.Raw capacity) :
    (sourceBit within ports index).get ((layout within ports).grouping state) =
      (ports.source.fieldValue fieldWidth state).val.testBit index.val :=
  (FullPlacement.ofWires_read _ _ (arithmetic_total within ports)
    (Frame.encoding_surjective capacity) (completeWires within ports)
    (sourceBit within ports index) (ports.source.fieldBit within index)
    (completeWires_source within ports index) state).trans
      (WordPort.fieldBit_get within ports.source index state)

lemma target_bit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) (state : Frame.Raw capacity) :
    (targetBit within ports index).get ((layout within ports).grouping state) =
      (ports.target.fieldValue fieldWidth state).val.testBit index.val :=
  (FullPlacement.ofWires_read _ _ (arithmetic_total within ports)
    (Frame.encoding_surjective capacity) (completeWires within ports)
    (targetBit within ports index) (ports.target.fieldBit within index)
    (completeWires_target within ports index) state).trans
      (WordPort.fieldBit_get within ports.target index state)

lemma multiplier_bit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin fieldWidth) (state : Frame.Raw capacity) :
    (multiplierBit within ports index).get ((layout within ports).grouping state) =
      (ports.multiplier.fieldValue fieldWidth state).val.testBit index.val :=
  (FullPlacement.ofWires_read _ _ (arithmetic_total within ports)
    (Frame.encoding_surjective capacity) (completeWires within ports)
    (multiplierBit within ports index) (ports.multiplier.fieldBit within index)
    (completeWires_multiplier within ports index) state).trans
      (WordPort.fieldBit_get within ports.multiplier index state)

lemma grouping_source {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity) :
    ((layout within ports).grouping state).1.1.1.1 =
      ports.source.fieldValue fieldWidth state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (sourceBit_get within ports index _).symm.trans (source_bit_get within ports index state)

lemma grouping_target {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity) :
    ((layout within ports).grouping state).1.1.1.2 =
      ports.target.fieldValue fieldWidth state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (targetBit_get within ports index _).symm.trans (target_bit_get within ports index state)

lemma grouping_multiplier {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity) :
    ((layout within ports).grouping state).2.1 =
      ports.multiplier.fieldValue fieldWidth state := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  exact (multiplierBit_get within ports index _).symm.trans
    (multiplier_bit_get within ports index state)


/-- Full field capacity recovers the complete original source value symbolically. -/
lemma grouping_source_full (capacity : Nat) (ports : PortAssignment)
    (state : Frame.Raw capacity) :
    ((layout (Nat.le_refl capacity) ports).grouping state).1.1.1.1 =
      ports.source.value state :=
  (grouping_source (Nat.le_refl capacity) ports state).trans
    (WordPort.fieldValue_full capacity ports.source state)

/-- Full field capacity recovers the complete original target value symbolically. -/
lemma grouping_target_full (capacity : Nat) (ports : PortAssignment)
    (state : Frame.Raw capacity) :
    ((layout (Nat.le_refl capacity) ports).grouping state).1.1.1.2 =
      ports.target.value state :=
  (grouping_target (Nat.le_refl capacity) ports state).trans
    (WordPort.fieldValue_full capacity ports.target state)

/-- Full field capacity recovers the complete original multiplier value symbolically. -/
lemma grouping_multiplier_full (capacity : Nat) (ports : PortAssignment)
    (state : Frame.Raw capacity) :
    ((layout (Nat.le_refl capacity) ports).grouping state).2.1 =
      ports.multiplier.value state :=
  (grouping_multiplier (Nat.le_refl capacity) ports state).trans
    (WordPort.fieldValue_full capacity ports.multiplier state)

/-- The actual reduction pool position inside the arithmetic grouping. -/
def reductionPort {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit (arithmeticEncoding within ports) :=
  prodLeftBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodLeftBit (.prod (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool)
      (.prod .bool .bool)
      (prodRightBit (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool boolBit))

/-- The actual latch pool position inside the arithmetic grouping. -/
def latchPort {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit (arithmeticEncoding within ports) :=
  prodLeftBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodRightBit (.prod (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool)
      (.prod .bool .bool) (prodLeftBit .bool .bool boolBit))

/-- The actual lowering pool position inside the arithmetic grouping. -/
def loweringPort {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit (arithmeticEncoding within ports) :=
  prodLeftBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodRightBit (.prod (.prod (.finIdentity fieldWidth) (.finIdentity fieldWidth)) .bool)
      (.prod .bool .bool) (prodRightBit .bool .bool boolBit))

/-- The original ordered reduction/latch/lowering flags, independently of data values. -/
def arithmeticFlagPort {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin 3) : EncodedBit (arithmeticEncoding within ports) :=
  if index.val = 0 then reductionPort within ports
  else if index.val = 1 then latchPort within ports else loweringPort within ports

private lemma arithmeticFlagPort_wire {fieldWidth capacity : Nat}
    (within : fieldWidth ≤ capacity) (ports : PortAssignment) (index : Fin 3) :
    (arithmeticFlagPort within ports index).wire.val = fieldWidth + fieldWidth + index.val := by
  fin_cases index <;> rfl

private lemma completeWires_flag {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin 3) :
    completeWires within ports (arithmeticFlagPort within ports index).wire =
      (arithmeticFlag capacity index).wire := by
  have sourceWire : (arithmeticFlagPort within ports index).wire =
      (⟨fieldWidth + fieldWidth + index.val, by
        change fieldWidth + fieldWidth + index.val <
          fieldWidth + fieldWidth + 3 + (fieldWidth + (subsystem within ports).complementWidth)
        have bounded := index.isLt
        omega⟩ : Fin (arithmeticEncoding within ports).width) :=
    Fin.ext (arithmeticFlagPort_wire within ports index)
  rw [sourceWire]
  change (subsystem within ports).completedWires
    (Fin.castAdd (subsystem within ports).complementWidth
      (Fin.castAdd fieldWidth (Fin.natAdd (fieldWidth + fieldWidth) index))) = _
  erw [WireSubsystem.completedWires_source]
  change pickPosition within ports (prefixPicks fieldWidth _) = _
  erw [prefixPicks_flag]
  rfl

lemma arithmeticFlagPort_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin 3) (state : Frame.Raw capacity) :
    (arithmeticFlagPort within ports index).get ((layout within ports).grouping state) =
      (arithmeticFlag capacity index).get state :=
  FullPlacement.ofWires_read _ _ (arithmetic_total within ports)
    (Frame.encoding_surjective capacity) (completeWires within ports)
    (arithmeticFlagPort within ports index) (arithmeticFlag capacity index)
    (completeWires_flag within ports index) state

private lemma high_ne_field {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (observed selected : WordPort) (index : Fin capacity) (above : fieldWidth ≤ index.val)
    (field : Fin fieldWidth) :
    (observed.bit capacity index).wire ≠ (selected.fieldBit within field).wire := by
  intro same
  have pairs : (observed, index) = (selected, Frame.Field.index within field) :=
    WordPort.bit_port_injective capacity same
  have values := congrArg (fun pair : WordPort × Fin capacity => pair.2.val) pairs
  change index.val = field.val at values
  have bounded := field.isLt
  omega

/-- Every actual high capacity position of all three words lies in the retained complement. -/
lemma high_payload_outside {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (port : WordPort) (index : Fin capacity)
    (above : fieldWidth ≤ index.val) :
    (port.bit capacity index).wire ∉ Set.range (subsystem within ports).wires := by
  rintro ⟨selected, same⟩
  change pickPosition within ports (prefixPicks fieldWidth selected) = _ at same
  generalize prefixPicks fieldWidth selected = picked at same
  rcases picked with ((source | target) | flag) | multiplier
  · exact high_ne_field within port ports.source index above source.rev same.symm
  · exact high_ne_field within port ports.target index above target.rev same.symm
  · exact word_flag_disjoint capacity port index flag same.symm
  · exact high_ne_field within port ports.multiplier index above multiplier.rev same.symm

private def complementIndex {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (selected : WireSubsystem source target) (bit : selected.Complement) :
    Fin selected.complementWidth := Fintype.equivFin selected.Complement bit

private lemma completed_complementIndex {Source Target : Type}
    {source : BinaryLabelEncoding Source} {target : BinaryLabelEncoding Target}
    (selected : WireSubsystem source target) (bit : selected.Complement) :
    selected.completedWires (Fin.natAdd source.width (complementIndex selected bit)) = bit.val :=
  (selected.completedWires_complement (complementIndex selected bit)).trans
    (congrArg Subtype.val ((Fintype.equivFin selected.Complement).symm_apply_apply bit))

/-- An actual bit of the complete retained component, with its original binary order. -/
def restBit {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (index : Fin (subsystem within ports).complementWidth) :
    EncodedBit (arithmeticEncoding within ports) :=
  prodRightBit (coreEncoding fieldWidth)
    (.prod (.finIdentity fieldWidth) (restEncoding within ports))
    (prodRightBit (.finIdentity fieldWidth) (restEncoding within ports)
      (finIdentityBit (subsystem within ports).complementWidth index))

lemma retained_bit_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within ports).wires)
    (state : Frame.Raw capacity) :
    (restBit within ports
      (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)).get
        ((layout within ports).grouping state) = observed.get state := by
  apply FullPlacement.ofWires_read _ _ (arithmetic_total within ports)
    (Frame.encoding_surjective capacity) (completeWires within ports)
  refine (completeWires_apply within ports _
    (Fin.natAdd (prefixEncoding fieldWidth).width
      (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)) ?_).trans ?_
  · change (fieldWidth + fieldWidth + 3) +
        (fieldWidth + (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩).val) =
      (fieldWidth + fieldWidth + 3 + fieldWidth) +
        (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩).val
    omega
  · exact completed_complementIndex (subsystem within ports) ⟨observed.wire, outside⟩

/-- Retaining the actual completed component retains every original unselected physical bit. -/
lemma retained_observed_same {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (initial final : Frame.Raw capacity)
    (restSame : ((layout within ports).grouping final).2.2 =
      ((layout within ports).grouping initial).2.2)
    (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within ports).wires) :
    observed.get final = observed.get initial := by
  have first := retained_bit_get within ports observed outside initial
  have last := retained_bit_get within ports observed outside final
  have sameReads :
      (restBit within ports
        (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)).get
          ((layout within ports).grouping final) =
      (restBit within ports
        (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)).get
          ((layout within ports).grouping initial) :=
    congrArg (fun rest : Rest within ports =>
      (finIdentityBit (subsystem within ports).complementWidth
        (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)).get rest) restSame
  exact last.symm.trans (sameReads.trans first)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Placement
