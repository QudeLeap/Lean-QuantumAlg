/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse.Selected.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Sparse.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Save.Inactive.Control

/-!
# Enable-controlled and normal-controlled sparse saves

Both instances specialize the same selected sparse save. The normal-controlled
instance equals `Sparse.program`; the enable-controlled instance uses the retained
enable bit. Division uses that enable control after `firstResident` restores the
normal bit. The two physical controls are not assumed to be globally equal.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse

namespace Control

noncomputable section

variable (params : Arithmetic.Sparse.Parameters) {capacity : Nat}
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)

/-- Original N is physically outside every selected field word and arithmetic flag. -/
lemma normal_outside {fieldWidth : Nat} (placement : fieldWidth ≤ capacity) :
    (Inactive.Control.normal capacity).bit.wire ∉
      Set.range (Placement.subsystem placement Selected.ports).wires :=
  Placement.suffix_outside placement Selected.ports (Frame.normalBit capacity)
    (by rw [Frame.normalBit_wire]; omega)

/-- The complete original N-controlled native Horner program is the direct selected instance. -/
lemma normal_horner :
    Selected.horner params within odd (Inactive.Control.normal capacity)
      (normal_outside within) = horner params within odd := rfl

/-- Complete native syntax with the full false-control copy equals the accepted old N path. -/
lemma normal_program :
    Selected.program params within odd (Inactive.Control.normal capacity)
      (normal_outside within) = program params within odd := rfl

/-- All raw labels, rather than only selected numerical readouts, recover the old N action. -/
lemma normal_step (state : Frame.Raw capacity) :
    Selected.step params within odd (Inactive.Control.normal capacity)
      (normal_outside within) state = step params within odd state := rfl

/-- The genuine enable pool bit is outside the same actual selected sparse prefix. -/
lemma enable_outside (positive : 0 < capacity) :
    (Inactive.Control.enable capacity positive).bit.wire ∉
      Set.range (Placement.subsystem within Selected.ports).wires :=
  Phase.Enable.outside within Selected.ports positive

/-- Division's same sparse save with its genuine original E bit, independently of restored N. -/
def enableProgram : Native.SparseClean.Circuit capacity :=
  Selected.program params within odd
    (Inactive.Control.enable capacity (Phase.Enable.capacity_pos params within))
    (enable_outside params within (Phase.Enable.capacity_pos params within))

/-- Complete-label action of that identical E-selected native save. -/
def enableStep : Frame.Raw capacity → Frame.Raw capacity :=
  Selected.step params within odd
    (Inactive.Control.enable capacity (Phase.Enable.capacity_pos params within))
    (enable_outside params within (Phase.Enable.capacity_pos params within))

/-- This exact E selector lifts to the actual complete Window enable lens. -/
lemma enable_window :
    Point.Window.pointBit capacity
      (Inactive.Control.enable capacity (Phase.Enable.capacity_pos params within)).bit =
        Point.Window.Enable.outputBit capacity :=
  Inactive.Control.enable_window capacity (Phase.Enable.capacity_pos params within)

end

end Control

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Save.Sparse
