/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive.Selected
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable

/-!
# Enable-controlled and normal-controlled full-capacity saves

Both instances use the same selected save with different control positions.
The normal-controlled program is definitionally `Inactive.program`; the enable
control uses the retained enable bit independently of the restored normal bit.
The lemmas identify each instance's layout and state transition.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Inactive

namespace Control

noncomputable section

open EncodedBit

def normal (capacity : Nat) : Selected.Selector capacity where
  bit := Frame.normalBit capacity
  outsideSource := (Inactive.layout capacity).controlSource
  outsideTarget := (Inactive.layout capacity).controlTarget
  outsideLatch := (Inactive.layout capacity).controlWork

def enable (capacity : Nat) (positive : 0 < capacity) : Selected.Selector capacity where
  bit := Phase.Enable.flag capacity positive
  outsideSource := Phase.Enable.word_ne capacity positive .numerator
  outsideTarget := Phase.Enable.word_ne capacity positive .work1
  outsideLatch := Phase.Enable.arithmeticFlag_ne capacity positive ⟨1, by decide⟩

lemma normal_layout (capacity : Nat) :
    Selected.layout (normal capacity) = Inactive.layout capacity := rfl

/-- The same full program, not only a matching resource number, is the N instance. -/
lemma normal_program (capacity : Nat) :
    Selected.program (normal capacity) = Inactive.program capacity := rfl

lemma normal_step (capacity : Nat) (state : Frame.Raw capacity) :
    Selected.step (normal capacity) state = Inactive.step capacity state := rfl

lemma enable_window (capacity : Nat) (positive : 0 < capacity) :
    Point.Window.pointBit capacity (enable capacity positive).bit =
      Point.Window.Enable.outputBit capacity :=
  Phase.Enable.window_flag capacity positive

end

end Control

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Inactive
