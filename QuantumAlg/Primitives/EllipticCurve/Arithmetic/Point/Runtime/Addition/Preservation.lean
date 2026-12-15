/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Window

/-!
# Retained point metadata for runtime modular addition

The actual controlled addition retains its entire complementary label. Every
original point bit outside the selected field payloads is unchanged, including
the full scan pool and the independent point controls. These identities hold
for arbitrary workspace contents and do not require initialized arithmetic.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit BinaryLabelEncoding RuntimeCoordinates
open MAU.Inversion.SharedEEA

variable (w : Nat) (ports : PortAssignment)

/-- The complete complementary label is retained on every arithmetic input. -/
lemma step_complement (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ((placement w ports).grouping (step w ports state)).2 =
      ((placement w ports).grouping state).2 := by
  have retained := congrArg (fun pair => pair.2) (grouped_step w ports state)
  exact retained

private lemma lifted_wire_ne (first second : EncodedBit (Frame.encoding (w + 1)))
    (different : first.wire ≠ second.wire) :
    (RuntimeControlled.frameBit w (w + 1) first).wire ≠
      (RuntimeControlled.frameBit w (w + 1) second).wire := by
  intro same
  apply different
  apply Fin.ext
  have positions := congrArg Fin.val same
  change (RuntimeWorkspace.encoding w).width + first.wire.val =
    (RuntimeWorkspace.encoding w).width + second.wire.val at positions
  exact Nat.add_left_cancel positions

private lemma frameBit_outside_addition (bit : EncodedBit (Frame.encoding (w + 1)))
    (separate : RuntimeControlled.PayloadSeparate (Nat.le_succ w) (words ports) bit)
    (control : bit.wire ≠ (ordinaryControls w ports).control.wire)
    (work : bit.wire ≠ (ordinaryControls w ports).work.wire) :
    (RuntimeControlled.frameBit w (w + 1) bit).wire ∉
      Set.range (subsystem w ports).wires := by
  have outside : ∀ selected :
      Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width ⊕ Fin 2,
      picks w ports selected ≠ (RuntimeControlled.frameBit w (w + 1) bit).wire := by
    intro selected same
    rcases selected with native | flag
    · exact RuntimeControlled.frameBit_outside (Nat.le_succ w) (words ports) bit
        separate ⟨rootWire w native, same⟩
    · fin_cases flag
      · exact lifted_wire_ne w bit (ordinaryControls w ports).control control same.symm
      · exact lifted_wire_ne w bit (ordinaryControls w ports).work work same.symm
  rintro ⟨index, same⟩
  exact outside (finSumFinEquiv.symm index) same

/-- Point bits outside the three low field payloads retain their exact original values. -/
lemma frameBit_preserved (bit : EncodedBit (Frame.encoding (w + 1)))
    (separate : RuntimeControlled.PayloadSeparate (Nat.le_succ w) (words ports) bit)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    bit.get (step w ports state).2 = bit.get state.2 := by
  by_cases control : bit.wire = (ordinaryControls w ports).control.wire
  · have same : bit = (ordinaryControls w ports).control :=
      EncodedBit.eq_of_wire_eq bit (ordinaryControls w ports).control control
    rw [same]
    exact control_preserved w ports state
  by_cases work : bit.wire = (ordinaryControls w ports).work.wire
  · have same : bit = (ordinaryControls w ports).work :=
      EncodedBit.eq_of_wire_eq bit (ordinaryControls w ports).work work
    rw [same]
    exact work_preserved w ports state
  exact (subsystem w ports).full_step_other_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (RuntimeControlled.frameBit w (w + 1) bit)
    (frameBit_outside_addition w ports bit separate control work)
    (fun label =>
      (if label.2.1 then
          MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) label.1 else label.1,
        label.2)) state

/-- The external point control remains arbitrary and unchanged. -/
lemma pointControl_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (Frame.pointControlBit (w + 1)).get (step w ports state).2 =
      (Frame.pointControlBit (w + 1)).get state.2 :=
  frameBit_preserved w ports _
    (RuntimeControlled.suffix_separate (Nat.le_succ w) (words ports) _
      (by rw [Frame.pointControlBit_wire])) state

/-- Addition retains the independent normal selector without assuming its value. -/
lemma normal_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (Frame.normalBit (w + 1)).get (step w ports state).2 =
      (Frame.normalBit (w + 1)).get state.2 :=
  frameBit_preserved w ports _
    (RuntimeControlled.suffix_separate (Nat.le_succ w) (words ports) _
      (by
        change (Scanned.encoding (w + 1)).width + (w + 1) ≤ _
        rw [Frame.normalBit_wire]
        omega)) state

private lemma scan_pool_separate (bit : EncodedBit (Scanned.encoding (w + 1)))
    (afterSource : (MAU.Inversion.SharedEEA.encoding (w + 1)).width ≤ bit.wire.val) :
    RuntimeControlled.PayloadSeparate (Nat.le_succ w) (words ports)
      (Frame.scanBit (w + 1) bit) := by
  intro role index same
  have positions := congrArg Fin.val same
  rw [WordPort.fieldBit_wire, Frame.scanBit_wire] at positions
  change WordPort.physicalIndex (w + 1) (words ports role)
    (Frame.Field.index (Nat.le_succ w) index) = bit.wire.val at positions
  have beforeScanEnd := bit.wire.isLt
  have fieldBound := (Frame.Field.index (Nat.le_succ w) index).isLt
  have sourceWidth := MAU.Inversion.SharedEEA.encoding_width (w + 1)
  generalize words ports role = port at positions
  cases port <;> simp only [WordPort.physicalIndex] at positions <;> omega

/-- The complete address, prefix and conjunction pool survives every addition input. -/
lemma scanPool_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (step w ports state).2.1.1.2 = state.2.1.1.2 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply BitVec.eq_of_getMsbD_eq
    intro index within
    have actual := frameBit_preserved w ports
      (Frame.scanBit (w + 1) (Scanned.addressBit (w + 1) ⟨index, within⟩))
      (scan_pool_separate w ports _ (by rw [Scanned.addressBit_wire]; omega)) state
    simpa only [Frame.scanBit_get, Scanned.addressBit_get] using actual
  · apply BitVec.eq_of_getMsbD_eq
    intro index within
    have actual := frameBit_preserved w ports
      (Frame.scanBit (w + 1) (Scanned.prefixBit (w + 1) ⟨index, within⟩))
      (scan_pool_separate w ports _ (by rw [Scanned.prefixBit_wire]; omega)) state
    simpa only [Frame.scanBit_get, Scanned.prefixBit_get] using actual
  · exact frameBit_preserved w ports
      (Frame.scanBit (w + 1) (Scanned.conjunctionBit (w + 1)))
      (scan_pool_separate w ports _ (by rw [Scanned.conjunctionBit_wire]; omega)) state

/-- All three original suffix controls retain their complete joint value. -/
lemma pointControls_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    (step w ports state).2.2 = state.2.2 :=
  Prod.ext (pointControl_preserved w ports state)
    (Prod.ext (normal_preserved w ports state) (work_preserved w ports state))

/-- Whole-window addition retains the original selector pool, initialized or dirty. -/
lemma windowStep_scanPool (state : RuntimeBank.Prefix w) :
    (windowStep w ports state).2.1.1.1.2 = state.2.1.1.1.2 :=
  scanPool_preserved w ports (state.1, state.2.1)

/-- Whole-window addition retains C, N and W beside the complete address and extra selector word. -/
lemma windowStep_pointControls (state : RuntimeBank.Prefix w) :
    (windowStep w ports state).2.1.2 = state.2.1.2 :=
  pointControls_preserved w ports (state.1, state.2.1)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
