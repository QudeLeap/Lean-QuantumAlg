/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Unlookup
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor.Action
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Fiber.Set

/-!
# Full payload updates commute with the actual control transfer

The digit reads the original stream control and address. Neither the digit,
enable nor normal selector overlaps a numerical payload. Consequently the
actual preparation and restoration cancel even when a complete payload was
updated between them. Every tail and all other caller systems remain present.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Control

noncomputable section

open QuantumAlg EncodedBit
open EncodedBit.WindowLookup

private lemma flip_set_comm {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
    (word : Word encoding width) (value : Fin (2 ^ width))
    (observed : EncodedBit encoding) (outside : ∀ index, (word.bit index).wire ≠ observed.wire)
    (state : Data) :
    observed.flip (resultSetConstant word value state) =
      resultSetConstant word value (observed.flip state) := by
  let mask (source : Data) : Fin (2 ^ width) :=
    ⟨Nat.ofBits (fun index => (word.bit index).get source ^^ value.val.testBit index.val),
      Nat.ofBits_lt_two_pow _⟩
  change observed.flip (Word.xorConstantStep word (mask state) state) =
    Word.xorConstantStep word (mask (observed.flip state)) (observed.flip state)
  have reads : (fun index => (word.bit index).get (observed.flip state) ^^
      value.val.testBit index.val) =
      (fun index => (word.bit index).get state ^^ value.val.testBit index.val) := by
    funext index
    rw [get_flip_of_wire_ne observed (word.bit index) (outside index).symm]
  have masks : mask (observed.flip state) = mask state :=
    Fin.ext (congrArg Nat.ofBits reads)
  rw [masks]
  exact Word.action_xorConstantStep_comm observed.flip word _
    (fun index original => flip_comm observed (word.bit index) original) state

variable (capacity : Nat) (positive : 0 < capacity) (port : WordPort)

private def payload : Word (Window.encoding capacity) capacity :=
  Window.resultWord (Nat.le_refl capacity) port

private lemma normal_payload_ne (index : Fin capacity) :
    (normalBit capacity).wire ≠ ((payload capacity port).bit index).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (normalBit capacity).wire.val =
    (Window.pointBit capacity (port.bit capacity index)).wire.val at positions
  rw [normalBit_wire, Window.pointBit_wire, WordPort.bit_wire] at positions
  have bounded := index.isLt
  have scanned := MAU.Inversion.SharedEEA.Scanned.encoding_width capacity
  cases port <;> simp only [WordPort.physicalIndex] at positions <;> omega

include positive in
private lemma enable_payload_ne (index : Fin capacity) :
    (Window.Enable.outputBit capacity).wire ≠ ((payload capacity port).bit index).wire :=
  Call.Phase.Enable.window_word_ne capacity positive port index

private lemma digit_payload_ne (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (digit : Fin (width + 1)) (index : Fin capacity) :
    (Window.digitBit capacity stream width bounded digit).wire ≠
      ((payload capacity port).bit index).wire := by
  intro same
  have positions := congrArg Fin.val same
  change (Window.digitBit capacity stream width bounded digit).wire.val =
    (Window.pointBit capacity (port.bit capacity index)).wire.val at positions
  rw [Window.digitBit_wire, Window.pointBit_wire, WordPort.bit_wire] at positions
  have indexBound := index.isLt
  have scanned := MAU.Inversion.SharedEEA.Scanned.encoding_width capacity
  have frame : (Frame.encoding capacity).width =
      (MAU.Inversion.SharedEEA.Scanned.encoding capacity).width + capacity + 3 := rfl
  cases port <;> simp only [WordPort.physicalIndex] at positions <;>
    split_ifs at positions <;> omega

include positive in
private lemma copy_set_payload (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    copyStep capacity (resultSetConstant (payload capacity port) value state) =
      resultSetConstant (payload capacity port) value (copyStep capacity state) := by
  have same := resultSetConstant_observed (payload capacity port) value
    (Window.Enable.outputBit capacity)
    (fun index => (enable_payload_ne capacity positive port index).symm) state
  unfold copyStep cnotStep
  rw [same]
  split
  · exact flip_set_comm (payload capacity port) value (normalBit capacity)
      (fun index => (normal_payload_ne capacity port index).symm) state
  · rfl

include positive in
private lemma toggle_set_payload (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    Window.Enable.step capacity stream width bounded
        (resultSetConstant (payload capacity port) value state) =
      resultSetConstant (payload capacity port) value
        (Window.Enable.step capacity stream width bounded state) := by
  have same : (∀ index, (Window.digitBit capacity stream width bounded index).get
      (resultSetConstant (payload capacity port) value state) = false) ↔
      (∀ index, (Window.digitBit capacity stream width bounded index).get state = false) := by
    apply forall_congr'
    intro index
    rw [resultSetConstant_observed (payload capacity port) value
      (Window.digitBit capacity stream width bounded index)
      (fun bit => (digit_payload_ne capacity port stream width bounded index bit).symm)]
  change (if ∀ index, (Window.digitBit capacity stream width bounded index).get
      (resultSetConstant (payload capacity port) value state) = false then _ else _) =
    resultSetConstant (payload capacity port) value
      (if ∀ index, (Window.digitBit capacity stream width bounded index).get state = false
        then _ else _)
  by_cases zero : ∀ index,
      (Window.digitBit capacity stream width bounded index).get state = false
  · rw [ite_eq_left (same.mpr zero), ite_eq_left zero]
  · rw [ite_eq_right (fun matched => zero (same.mp matched)), ite_eq_right zero]
    exact flip_set_comm (payload capacity port) value (Window.Enable.outputBit capacity)
      (fun index => (enable_payload_ne capacity positive port index).symm) state

include positive in
/-- Actual preparation commutes with a complete original numerical payload update. -/
lemma prepare_set_payload (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    prepareStep capacity stream width bounded
        (resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value state) =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value
        (prepareStep capacity stream width bounded state) := by
  change Window.Enable.step capacity stream width bounded
    (copyStep capacity (resultSetConstant (payload capacity port) value state)) = _
  rw [copy_set_payload capacity positive port,
    toggle_set_payload capacity positive port]
  rfl

include positive in
/-- The two real control transfers cancel around a saved complete payload value. -/
lemma prepare_saved_restore (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    prepareStep capacity stream width bounded
        (resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value
          (restoreStep capacity stream width bounded state)) =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value state := by
  rw [prepare_set_payload capacity positive port, prepare_restore]

/-- Actual restoration commutes with a complete numerical payload update. -/
lemma restore_set_payload (capacity : Nat) (positive : 0 < capacity)
    (port : WordPort) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (value : Fin (2 ^ capacity)) (state : Window.Raw capacity) :
    Window.Control.restoreStep capacity stream width bounded
        (resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value state) =
      resultSetConstant (Window.resultWord (Nat.le_refl capacity) port) value
        (Window.Control.restoreStep capacity stream width bounded state) := by
  have actual := congrArg (Window.Control.restoreStep capacity stream width bounded)
    (Window.Control.prepare_saved_restore capacity positive port stream width bounded value state)
  rw [Window.Control.restore_prepare] at actual
  exact actual.symm


end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Control
