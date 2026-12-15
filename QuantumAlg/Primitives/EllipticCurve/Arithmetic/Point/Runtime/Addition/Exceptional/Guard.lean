/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Readout
import all QuantumAlg.Components.Encoded.BitGates.Predicate.Negative

/-!
# Actual negative-N guard in the paid runtime workspace

E and N are the original point systems. A real saved-history position of
the separately prepared workspace receives their conjunction E and not N.
The initial zero value follows from the real loaded workspace, without
using either operand's high bit. Arithmetic may use this position only at
an entry where the saved-history workspace has been restored.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

namespace Exceptional

noncomputable section

open EncodedBit BinaryLabelEncoding
open MAU.Multiplication.RuntimeModulus

/-- A nontrivial modulus fitting the actual field word supplies the positive physical width. -/
lemma positive_of_nontrivial_modulus {w : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w) (nontrivial : 1 < spec.modulus) :
    0 < w := by
  cases w with
  | zero =>
      have fitted := spec.le_capacity
      change spec.modulus ≤ 1 at fitted
      omega
  | succ width => exact Nat.zero_lt_succ width

variable (w : Nat) (positive : 0 < w)

private def historyPosition : Fin (Bank.historyEncoding (w + 1) w).width :=
  ⟨0, by rw [Bank.history_width]; exact Nat.mul_pos positive (Nat.zero_lt_succ w)⟩

private def historyBit : EncodedBit (Bank.historyEncoding (w + 1) w) :=
  fullBit (RuntimeNative.history_total (w + 1) w) (historyPosition w positive)

/-- One actual saved-history bit; no additional physical system is allocated. -/
def workspaceLatch : EncodedBit (RuntimeWorkspace.encoding w) :=
  prodRightBit (finIdentity (w + 1))
    (.prod RuntimeWorkspace.flagsEncoding
      (.prod (finIdentity w) (Bank.historyEncoding (w + 1) w)))
    (prodRightBit RuntimeWorkspace.flagsEncoding
      (.prod (finIdentity w) (Bank.historyEncoding (w + 1) w))
      (prodRightBit (finIdentity w) (Bank.historyEncoding (w + 1) w)
        (historyBit w positive)))

/-- The guard target is the same workspace bit beside the entire original point label. -/
def latch : EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)) :=
  prodLeftBit (RuntimeWorkspace.encoding w) (Frame.encoding (w + 1))
    (workspaceLatch w positive)

/-- The native guard reads the actual E system, not the genuine N selector or source digit. -/
def enable : EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)) :=
  RuntimeControlled.frameBit w (w + 1)
    (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w))

/-- The original N system is independently retained as the negative control. -/
def normal : EncodedBit (RuntimeWorkspace.prefixEncoding w (w + 1)) :=
  RuntimeControlled.frameBit w (w + 1) (Frame.normalBit (w + 1))

lemma latch_frame_ne (bit : EncodedBit (Frame.encoding (w + 1))) :
    (latch w positive).wire ≠ (RuntimeControlled.frameBit w (w + 1) bit).wire := by
  intro same
  have values := congrArg Fin.val same
  have bounded := (workspaceLatch w positive).wire.isLt
  change (workspaceLatch w positive).wire.val =
    (RuntimeWorkspace.encoding w).width + bit.wire.val at values
  omega

lemma enable_normal_ne : (enable w).wire ≠ (normal w).wire := by
  intro same
  have values := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width +
      (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).wire.val =
    (RuntimeWorkspace.encoding w).width + (Frame.normalBit (w + 1)).wire.val at values
  rw [Call.Phase.Enable.flag_wire, Frame.normalBit_wire,
    MAU.Inversion.SharedEEA.Scanned.encoding_width,
    MAU.Inversion.SharedEEA.encoding_width] at values
  omega

/-- The real modulus loader retains the already prepared zero saved-history position. -/
lemma latch_loaded (modulus : Fin (2 ^ (w + 1))) (point : Frame.Raw (w + 1)) :
    (latch w positive).get (RuntimeWorkspace.withModulus w modulus, point) = false := by
  change ((Bank.historyEncoding (w + 1) w).encode
    (Bank.zeroHistory (w + 1) w)).val.testBit
      (WireAddress.bitIndex (historyPosition w positive)).val = false
  simp only [Bank.zeroHistory_encoding, Nat.zero_testBit]

/-- Three real elementary gates compute E and not N into that existing latch. -/
def guard : List (GateSpec (RuntimeWorkspace.prefixEncoding w (w + 1))) :=
  GateSpec.negativeConjunction (enable w) (normal w) (latch w positive)
    (enable_normal_ne w)
    (latch_frame_ne w positive (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w))).symm
    (latch_frame_ne w positive (Frame.normalBit (w + 1))).symm

/-- Exact complete-label action of the original negative-control gate word. -/
lemma guard_step (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    GateSpec.stepList (guard w positive) state =
      if (enable w).get state && !(normal w).get state then
        (latch w positive).flip state else state :=
  GateSpec.negativeConjunction_step _ _ _ _ _ _ state

/-- Every positive-control value survives computing the actual guard. -/
lemma guard_enable (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (enable w).get (GateSpec.stepList (guard w positive) state) = (enable w).get state := by
  rw [guard_step]
  split
  · exact get_flip_of_wire_ne _ _
      (latch_frame_ne w positive (Call.Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w))) state
  · rfl

/-- The actual negative control is restored after its two X gates. -/
lemma guard_normal (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (normal w).get (GateSpec.stepList (guard w positive) state) = (normal w).get state := by
  rw [guard_step]
  split
  · exact get_flip_of_wire_ne _ _
      (latch_frame_ne w positive (Frame.normalBit (w + 1))) state
  · rfl

/-- Computing the real guard XORs exactly E and not N into the retained latch. -/
lemma guard_latch (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (latch w positive).get (GateSpec.stepList (guard w positive) state) =
      ((latch w positive).get state ^^ ((enable w).get state && !(normal w).get state)) := by
  cases selected : (enable w).get state && !(normal w).get state <;>
    cases value : (latch w positive).get state <;>
    simp only [guard_step, selected, Bool.false_eq_true, ite_false, ite_true,
      get_flip_self, value] <;> rfl

/-- Repeating the guard restores every full label, including an arbitrary initial latch. -/
lemma guard_involutive (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    GateSpec.stepList (guard w positive) (GateSpec.stepList (guard w positive) state) = state := by
  rw [guard_step, guard_enable, guard_normal]
  cases selected : (enable w).get state && !(normal w).get state
  · simp only [Bool.false_eq_true, ite_false]
    rw [guard_step, selected]
    rfl
  · simp only [ite_true]
    rw [guard_step, selected]
    exact flip_flip _ state

/-- Both sides of the sandwich charge the complete X/Toffoli/X instruction list. -/
lemma guard_events :
    (guard w positive).map (GateSpec.event .empty) =
      [.gate .singleQubit, .gate .toffoli, .gate .singleQubit] := rfl

end

end Exceptional

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
