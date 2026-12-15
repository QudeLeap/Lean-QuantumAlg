/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement.Readout

/-!
# Actual retained C/N/W control coordinates

The complete placement retains the original three suffix controls as actual
bits of its retained component. These equations hold on arbitrary labels and
do not assume either a zero retained component or an arithmetic backend.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Placement

noncomputable section

open QuantumAlg.EncodedBit
open MAU.Inversion.SharedEEA

private lemma word_before_suffix (capacity : Nat) (port : WordPort) (index : Fin capacity) :
    (port.bit capacity index).wire.val < (Scanned.encoding capacity).width + capacity := by
  rw [WordPort.bit_wire]
  have within := index.isLt
  have scanWidth := Scanned.encoding_width capacity
  cases port <;> simp only [WordPort.physicalIndex] <;> omega

private lemma flag_before_suffix (capacity : Nat) (index : Fin 3) :
    (arithmeticFlag capacity index).wire.val <
      (Scanned.encoding capacity).width + capacity := by
  rw [arithmeticFlag_wire]
  have scanWidth := Scanned.encoding_width capacity
  have sourceWidth := MAU.Inversion.SharedEEA.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth at scanWidth
  unfold arithmeticFlagIndex NumberTheory.SharedEEA.ScanMetadata.addressWidth
  split_ifs <;> omega

private lemma subsystem_before_suffix {fieldWidth capacity : Nat}
    (within : fieldWidth ≤ capacity) (ports : PortAssignment)
    (index : Fin (prefixEncoding fieldWidth).width) :
    ((subsystem within ports).wires index).val <
      (Scanned.encoding capacity).width + capacity := by
  change (pickPosition within ports (prefixPicks fieldWidth index)).val < _
  rcases prefixPicks fieldWidth index with ((source | target) | flag) | multiplier
  · exact word_before_suffix capacity ports.source ⟨source.rev.val, by omega⟩
  · exact word_before_suffix capacity ports.target ⟨target.rev.val, by omega⟩
  · exact flag_before_suffix capacity flag
  · exact word_before_suffix capacity ports.multiplier ⟨multiplier.rev.val, by omega⟩

/-- Any original suffix bit is outside every selected field word and arithmetic flag. -/
lemma suffix_outside {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (bit : EncodedBit (Frame.encoding capacity))
    (afterOriginal : (Scanned.encoding capacity).width + capacity ≤ bit.wire.val) :
    bit.wire ∉ Set.range (subsystem within ports).wires := by
  rintro ⟨index, same⟩
  have before := subsystem_before_suffix within ports index
  have positions := congrArg Fin.val same
  omega

/-- The actual retained-coordinate lens of one unselected original physical bit. -/
def retainedPort {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within ports).wires) :
    EncodedBit (restEncoding within ports) :=
  BinaryLabelEncoding.finIdentityBit (subsystem within ports).complementWidth
    (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)

/-- Lifting the retained lens back through the complete placement names the original wire. -/
lemma retainedPort_physical {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within ports).wires) :
    completeWires within ports
      (restBit within ports (retainedPort within ports observed outside).wire).wire =
        observed.wire := by
  refine (completeWires_apply within ports _
    (Fin.natAdd (prefixEncoding fieldWidth).width
      (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩)) ?_).trans ?_
  · change (fieldWidth + fieldWidth + 3) +
        (fieldWidth + (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩).val) =
      (fieldWidth + fieldWidth + 3 + fieldWidth) +
        (complementIndex (subsystem within ports) ⟨observed.wire, outside⟩).val
    omega
  · exact completed_complementIndex (subsystem within ports) ⟨observed.wire, outside⟩

/-- Distinct actual original wires remain distinct inside the retained component. -/
lemma retainedPort_ne {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (first second : EncodedBit (Frame.encoding capacity))
    (firstOutside : first.wire ∉ Set.range (subsystem within ports).wires)
    (secondOutside : second.wire ∉ Set.range (subsystem within ports).wires)
    (different : first.wire ≠ second.wire) :
    (retainedPort within ports first firstOutside).wire ≠
      (retainedPort within ports second secondOutside).wire := by
  intro same
  apply different
  exact (retainedPort_physical within ports first firstOutside).symm.trans
    ((congrArg (fun index => completeWires within ports (restBit within ports index).wire)
      same).trans (retainedPort_physical within ports second secondOutside))

lemma retainedPort_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (observed : EncodedBit (Frame.encoding capacity))
    (outside : observed.wire ∉ Set.range (subsystem within ports).wires)
    (state : Frame.Raw capacity) :
    (retainedPort within ports observed outside).get
      ((layout within ports).grouping state).2.2 = observed.get state :=
  retained_bit_get within ports observed outside state

/-- The original caller-supplied coherent point control C, on its actual retained wire. -/
def savedPointControl {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit (restEncoding within ports) :=
  retainedPort within ports (Frame.pointControlBit capacity)
    (suffix_outside within ports (Frame.pointControlBit capacity)
      (by rw [Frame.pointControlBit_wire]))

/-- The original coherent normal-point selector N, on its actual retained wire. -/
def savedNormal {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit (restEncoding within ports) :=
  retainedPort within ports (Frame.normalBit capacity)
    (suffix_outside within ports (Frame.normalBit capacity)
      (by rw [Frame.normalBit_wire]; omega))

/-- The original work bit W, retained independently of both selectors. -/
def savedFusionWork {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) : EncodedBit (restEncoding within ports) :=
  retainedPort within ports (Frame.workBit capacity)
    (suffix_outside within ports (Frame.workBit capacity)
      (by rw [Frame.workBit_wire]; omega))

lemma savedPointControl_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity) :
    (savedPointControl within ports).get ((layout within ports).grouping state).2.2 =
      state.2.1 :=
  (retainedPort_get within ports (Frame.pointControlBit capacity) _ state).trans
    (Frame.pointControlBit_get capacity state)

lemma savedNormal_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity) :
    (savedNormal within ports).get ((layout within ports).grouping state).2.2 =
      state.2.2.1 :=
  (retainedPort_get within ports (Frame.normalBit capacity) _ state).trans
    (Frame.normalBit_get capacity state)

lemma savedFusionWork_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (state : Frame.Raw capacity) :
    (savedFusionWork within ports).get ((layout within ports).grouping state).2.2 =
      state.2.2.2 :=
  (retainedPort_get within ports (Frame.workBit capacity) _ state).trans
    (Frame.workBit_get capacity state)

lemma savedPointControl_ne_normal {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) :
    (savedPointControl within ports).wire ≠ (savedNormal within ports).wire := by
  apply retainedPort_ne
  intro same
  have positions := congrArg Fin.val same
  rw [Frame.pointControlBit_wire, Frame.normalBit_wire] at positions
  omega

lemma savedPointControl_ne_work {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) :
    (savedPointControl within ports).wire ≠ (savedFusionWork within ports).wire := by
  apply retainedPort_ne
  intro same
  have positions := congrArg Fin.val same
  rw [Frame.pointControlBit_wire, Frame.workBit_wire] at positions
  omega

lemma savedNormal_ne_work {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) :
    (savedNormal within ports).wire ≠ (savedFusionWork within ports).wire := by
  apply retainedPort_ne
  intro same
  have positions := congrArg Fin.val same
  rw [Frame.normalBit_wire, Frame.workBit_wire] at positions
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Placement
