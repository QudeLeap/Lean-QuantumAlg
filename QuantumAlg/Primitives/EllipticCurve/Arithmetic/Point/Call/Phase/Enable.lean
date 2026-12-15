/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Sparse
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Placement
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Enable.Ports
import all QuantumAlg.Components.Encoded.BitGates.BitEquality

/-!
# The actual whole-digit enable control inside the complete point frame

For positive physical capacity, enable is the original second address-pool bit.
Its full-capacity word and arithmetic-flag separation is proved geometrically,
independently of all quantum values. Legal sparse parameters derive positivity;
no global restriction is placed on Frame, Window or MAU zero-width geometry.
The Window theorem identifies the complete actual lens, including its flip.
Division uses this enable, while multiplication retains the independent N.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Enable

noncomputable section

open QuantumAlg.EncodedBit
open MAU.Inversion.SharedEEA

/-- Existing sparse parameter validity supplies positive actual frame capacity. -/
lemma capacity_pos (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
    (within : Arithmetic.Sparse.width params ≤ capacity) : 0 < capacity := by
  have lower := Arithmetic.Sparse.atLeastTwo params
  omega

/-- The actual original second address-pool system, with its genuine finite bound. -/
def flag (capacity : Nat) (positive : 0 < capacity) : EncodedBit (Frame.encoding capacity) :=
  Frame.scanBit capacity (Scanned.addressBit capacity ⟨1, by
    have sized := Nat.size_pos.mpr positive
    change 1 < capacity.size + 1
    omega⟩)

lemma flag_wire (capacity : Nat) (positive : 0 < capacity) :
    (flag capacity positive).wire.val = (MAU.Inversion.SharedEEA.encoding capacity).width + 1 := by
  rw [flag, Frame.scanBit_wire, Scanned.addressBit_wire]

/-- Enable is distinct from every physical position of all three complete capacity words. -/
lemma word_ne (capacity : Nat) (positive : 0 < capacity) (port : WordPort)
    (index : Fin capacity) :
    (flag capacity positive).wire ≠ (port.bit capacity index).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [flag_wire, WordPort.bit_wire] at positions
  have bound := index.isLt
  have originalWidth := MAU.Inversion.SharedEEA.encoding_width capacity
  have scanWidth := Scanned.encoding_width capacity
  unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
    NumberTheory.SharedEEA.ScanMetadata.addressWidth at scanWidth
  cases port <;> simp only [WordPort.physicalIndex] at positions <;> omega

/-- The same enable is distinct from reduction, latch and lowering, including slack capacity. -/
lemma arithmeticFlag_ne (capacity : Nat) (positive : 0 < capacity) (index : Fin 3) :
    (flag capacity positive).wire ≠ (arithmeticFlag capacity index).wire := by
  intro same
  have positions := congrArg Fin.val same
  rw [flag_wire, arithmeticFlag_wire] at positions
  have sized := Nat.size_pos.mpr positive
  unfold arithmeticFlagIndex NumberTheory.SharedEEA.ScanMetadata.addressWidth at positions
  split_ifs at positions <;> omega

/-- Only genuinely unselected existing systems supply the retained sparse control. -/
lemma outside {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (ports : PortAssignment) (positive : 0 < capacity) :
    (flag capacity positive).wire ∉ Set.range (Placement.subsystem within ports).wires := by
  rintro ⟨index, same⟩
  change Placement.pickPosition within ports (Placement.prefixPicks fieldWidth index) =
    (flag capacity positive).wire at same
  generalize Placement.prefixPicks fieldWidth index = selected at same
  rcases selected with ((source | target) | arithmetic) | multiplier
  · exact word_ne capacity positive ports.source (Frame.Field.index within source.rev) same.symm
  · exact word_ne capacity positive ports.target (Frame.Field.index within target.rev) same.symm
  · exact arithmeticFlag_ne capacity positive arithmetic same.symm
  · exact word_ne capacity positive ports.multiplier
      (Frame.Field.index within multiplier.rev) same.symm

/-- The retained sparse lens is the same original physical enable system. -/
lemma savedControl_wire {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (positive : 0 < capacity) :
    Placement.completeWires within Sparse.ports
        (Placement.restBit within Sparse.ports
          (Sparse.savedControl within (flag capacity positive)
            (outside within Sparse.ports positive)).wire).wire =
      (flag capacity positive).wire :=
  Sparse.savedControl_wire within (flag capacity positive) (outside within Sparse.ports positive)

lemma savedControl_get {fieldWidth capacity : Nat} (within : fieldWidth ≤ capacity)
    (positive : 0 < capacity) (state : Frame.Raw capacity) :
    (Sparse.savedControl within (flag capacity positive)
      (outside within Sparse.ports positive)).get
        ((Placement.layout within Sparse.ports).grouping state).2.2 =
      (flag capacity positive).get state :=
  Sparse.savedControl_get within (flag capacity positive)
    (outside within Sparse.ports positive) state

/-- The real Window enable and the lifted Frame enable are one complete semantic bit. -/
lemma window_flag (capacity : Nat) (positive : 0 < capacity) :
    Window.pointBit capacity (flag capacity positive) = Window.Enable.outputBit capacity := by
  apply EncodedBit.eq_of_wire_eq
  apply Fin.ext
  rw [Window.pointBit_wire, flag_wire]
  change (MAU.Inversion.SharedEEA.encoding capacity).width + 1 =
    (Window.poolPrefixBit capacity (1 : Fin 15)).wire.val
  rw [Window.poolPrefixBit_wire]
  have within : 1 < Window.poolWordWidth capacity := by
    unfold Window.poolWordWidth
    omega
  simp only [Fin.val_one]
  rw [ite_eq_left within]

/-- The actual Window control is distinct from every bit of each complete original word. -/
lemma window_word_ne (capacity : Nat) (positive : 0 < capacity) (port : WordPort)
    (index : Fin capacity) :
    (Window.Enable.outputBit capacity).wire ≠
      (Window.pointBit capacity (port.bit capacity index)).wire := by
  rw [← window_flag capacity positive]
  intro same
  apply word_ne capacity positive port index
  apply Fin.ext
  have positions := congrArg Fin.val same
  simpa only [Window.pointBit_wire] using positions

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Phase.Enable
