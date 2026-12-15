/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive.Control
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Controlled
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Layout

/-!
# Concrete runtime save and recomputation ports in the paid arithmetic bank

The field operand width is w, its native modulus and complete point words have
width w+1. Division selects the actual E pool bit; multiplication selects N.
The real original W bit supplies arbitrary borrowed lowering work. These are
physical exclusions only, with no numerical or clean-work input hypothesis.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime

noncomputable section

open EncodedBit BinaryLabelEncoding

/-- Actual Work2 source, A destination and full Y's low-field multiplier bits. -/
def saveWords : RuntimeCoordinates.Ports where
  toFun index := if index.val = 0 then .work2 else if index.val = 1 then .work1 else .numerator
  inj' := by
    intro first second same
    fin_cases first <;> fin_cases second <;> simp_all

/-- Actual Work2 source, Y destination and saved A's low-field multiplier bits. -/
def phaseWords : RuntimeCoordinates.Ports where
  toFun index := if index.val = 0 then .work2 else if index.val = 1 then .numerator else .work1
  inj' := by
    intro first second same
    fin_cases first <;> fin_cases second <;> simp_all

/-- Only the static arithmetic chronology selects between the existing physical E and N. -/
def selector (w : Nat) : Kind → Save.Inactive.Selected.Selector (w + 1)
  | .division => Save.Inactive.Control.enable (w + 1) (Nat.zero_lt_succ w)
  | .multiplication => Save.Inactive.Control.normal (w + 1)

lemma selector_window (w : Nat) (kind : Kind) :
    Window.pointBit (w + 1) (selector w kind).bit = windowSelector (w + 1) kind := by
  cases kind with
  | division => exact Save.Inactive.Control.enable_window (w + 1) (Nat.zero_lt_succ w)
  | multiplication => rfl

private lemma selector_separate (w : Nat) (words : RuntimeCoordinates.Ports) (kind : Kind) :
    RuntimeControlled.PayloadSeparate (Nat.le_succ w) words (selector w kind).bit := by
  cases kind with
  | division =>
      intro role index
      exact (Phase.Enable.word_ne (w + 1) (Nat.zero_lt_succ w) (words role)
        (Frame.Field.index (Nat.le_succ w) index)).symm
  | multiplication =>
      exact RuntimeControlled.suffix_separate (Nat.le_succ w) words
        (Frame.normalBit (w + 1)) (by
          change (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width + (w + 1) ≤ _
          rw [Frame.normalBit_wire]
          omega)

private lemma selector_work_ne (w : Nat) (kind : Kind) :
    (selector w kind).bit.wire ≠ (Frame.workBit (w + 1)).wire := by
  intro same
  have positions := congrArg Fin.val same
  cases kind with
  | division =>
      change (Phase.Enable.flag (w + 1) (Nat.zero_lt_succ w)).wire.val =
        (Frame.workBit (w + 1)).wire.val at positions
      rw [Phase.Enable.flag_wire, Frame.workBit_wire] at positions
      have scanWidth := MAU.Inversion.SharedEEA.Scanned.encoding_width (w + 1)
      have sourceWidth := MAU.Inversion.SharedEEA.encoding_width (w + 1)
      unfold NumberTheory.SharedEEA.ScanMetadata.poolWidth
        NumberTheory.SharedEEA.ScanMetadata.addressWidth at scanWidth
      omega
  | multiplication =>
      change (Frame.normalBit (w + 1)).wire.val =
        (Frame.workBit (w + 1)).wire.val at positions
      rw [Frame.normalBit_wire, Frame.workBit_wire] at positions
      omega

/-- Both actual selectors have a native control lowering against the same real operand bank. -/
def controlledPorts (w : Nat) (words : RuntimeCoordinates.Ports) (kind : Kind) :
    RuntimeControlled.Ports (Nat.le_succ w) words where
  control := (selector w kind).bit
  work := Frame.workBit (w + 1)
  control_separate := selector_separate w words kind
  work_separate := RuntimeControlled.suffix_separate (Nat.le_succ w) words
    (Frame.workBit (w + 1)) (by
      change (MAU.Inversion.SharedEEA.Scanned.encoding (w + 1)).width + (w + 1) ≤ _
      rw [Frame.workBit_wire]
      omega)
  different := selector_work_ne w kind

/-- An original complete Window bit retains its physical offset behind the paid bank. -/
def windowBit (w : Nat) (bit : EncodedBit (Window.encoding (w + 1))) :
    EncodedBit (RuntimeBank.prefixEncoding w) :=
  prodRightBit (RuntimeWorkspace.encoding w) (Window.encoding (w + 1)) bit

/-- Every high payload position remains in the actual full-capacity saved/corrected word. -/
def word (w : Nat) (port : WordPort) : Word (RuntimeBank.prefixEncoding w) (w + 1) :=
  ⟨fun index => windowBit w (Window.pointBit (w + 1) (port.bit (w + 1) index))⟩

/-- The same E or N lens is used by native arithmetic and paid stored-mask feedback. -/
def control (w : Nat) (kind : Kind) : EncodedBit (RuntimeBank.prefixEncoding w) :=
  windowBit w (Window.pointBit (w + 1) (selector w kind).bit)

lemma control_saved_ne (w : Nat) (kind : Kind) (index : Fin (w + 1)) :
    (control w kind).wire ≠ ((word w .work1).bit index).wire := by
  intro same
  apply (selector w kind).outsideTarget index
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width +
      (Window.pointBit (w + 1) (selector w kind).bit).wire.val =
    (RuntimeWorkspace.encoding w).width +
      (Window.pointBit (w + 1) (WordPort.work1.bit (w + 1) index)).wire.val at positions
  simpa only [Window.pointBit_wire, WordPort.bit] using Nat.add_left_cancel positions

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Runtime
