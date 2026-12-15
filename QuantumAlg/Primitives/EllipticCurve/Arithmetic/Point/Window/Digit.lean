/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Frame

/-!
# Actual digit ports, including an enable-only one-bit digit

The first physical system is the selected original C or W control. All
remaining systems are actual address positions. Zero address width selects
exactly that one independent control and never fabricates an address bit.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open MAU.Inversion.SharedEEA

/-- Actual enable followed by the requested prefix of the retained address word. -/
def digitBit (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) : EncodedBit (encoding capacity) :=
  Fin.cases (streamBit capacity stream)
    (fun bit => addressBit capacity ⟨bit.val, lt_of_lt_of_le bit.isLt bounded⟩) index

lemma digitBit_wire (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin (width + 1)) :
    (digitBit capacity stream width bounded index).wire.val =
      if index.val = 0 then
        (Scanned.encoding capacity).width + capacity + (if stream.val = 0 then 0 else 2)
      else (Frame.encoding capacity).width + (index.val - 1) := by
  refine Fin.cases ?_ (fun bit => ?_) index
  · exact streamBit_wire capacity stream
  · exact addressBit_wire capacity _

lemma digitBit_injective (capacity : Nat) (stream : Fin 2) (width : Nat)
    (bounded : width ≤ 15) :
    Function.Injective (fun index => (digitBit capacity stream width bounded index).wire) := by
  intro left right same
  apply Fin.ext
  have positions := congrArg Fin.val same
  rw [digitBit_wire, digitBit_wire] at positions
  have frameWidth : (Frame.encoding capacity).width =
      (Scanned.encoding capacity).width + capacity + 3 := rfl
  split_ifs at positions <;> omega

/-- A one-bit digit is the actual independent stream enable for every complete bank state. -/
lemma digitBit_single (capacity : Nat) (stream : Fin 2) (index : Fin 1) :
    digitBit capacity stream 0 (by omega) index = streamBit capacity stream := by
  have only : index = ⟨0, by decide⟩ := Subsingleton.elim _ _
  subst index
  rfl

/-- The original first physical digit position reads the selected stream control. -/
lemma digitBit_zero (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15) :
    digitBit capacity stream width bounded ⟨0, by omega⟩ = streamBit capacity stream := rfl

/-- The remaining physical digit positions retain the original address lenses. -/
lemma digitBit_succ (capacity : Nat) (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (index : Fin width) :
    digitBit capacity stream width bounded index.succ =
      addressBit capacity ⟨index.val, lt_of_lt_of_le index.isLt bounded⟩ := rfl

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
