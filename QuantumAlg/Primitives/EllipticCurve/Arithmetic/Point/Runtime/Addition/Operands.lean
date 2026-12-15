/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Addition.Readout

/-!
# Point words outside the two runtime addition operands

The native root contains only the low source and target payloads. The entire
third point word lies outside this root, including all its physical high bits.
Its complete value is retained for arbitrary arithmetic and workspace inputs.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition

noncomputable section

open EncodedBit RuntimeCoordinates

variable (w : Nat) (ports : PortAssignment)

private lemma native_frameBit_outside (bit : EncodedBit (Frame.encoding (w + 1)))
    (separate : ∀ (role : Fin 2) (index : Fin w),
      ((words ports ⟨role.val, by omega⟩).fieldBit (Nat.le_succ w) index).wire ≠ bit.wire) :
    (RuntimeControlled.frameBit w (w + 1) bit).wire ∉ Set.range (nativeWires w ports) := by
  rintro ⟨native, same⟩
  let selected := (bankPicks w).symm ((finCongr (bankEncoding_width w)) (rootWire w native))
  have roundtrip : bankPicks w selected =
      (finCongr (bankEncoding_width w)) (rootWire w native) :=
    (bankPicks w).apply_symm_apply _
  have physical : physicalPicks (Nat.le_succ w) (words ports) selected =
      (RuntimeControlled.frameBit w (w + 1) bit).wire := same
  rcases selected with workspace | payload
  · have positions := congrArg Fin.val physical
    have bounded := ((finCongr (RuntimeWorkspace.encoding_width w).symm) workspace).isLt
    change ((finCongr (RuntimeWorkspace.encoding_width w).symm) workspace).val =
      (RuntimeWorkspace.encoding w).width + bit.wire.val at positions
    omega
  · by_cases operand : payload.1.val < 2
    · let role : Fin 2 := ⟨payload.1.val, operand⟩
      have positions := congrArg Fin.val physical
      change (RuntimeWorkspace.encoding w).width +
        ((words ports payload.1).fieldBit (Nat.le_succ w) payload.2.rev).wire.val =
          (RuntimeWorkspace.encoding w).width + bit.wire.val at positions
      have actual : ((words ports payload.1).fieldBit (Nat.le_succ w) payload.2.rev).wire =
          bit.wire := Fin.ext (Nat.add_left_cancel positions)
      have sameRole : (⟨role.val, by omega⟩ : Fin 3) = payload.1 := Fin.ext rfl
      apply separate role payload.2.rev
      rw [sameRole]
      exact actual
    · have positions := congrArg Fin.val roundtrip
      change payloadIndex w payload = w * (w + 1) + native.val at positions
      have roleBound := payload.1.isLt
      have nativeBound : native.val < 3 * (w + 1) + 2 :=
        lt_of_lt_of_eq native.isLt (native_width w)
      have notFirst : payload.1.val ≠ 0 := by omega
      have notSecond : payload.1.val ≠ 1 := by omega
      simp only [payloadIndex, notFirst, notSecond, ite_false] at positions
      omega

/-- Every point bit outside the two source/target field operands retains its actual value. -/
lemma frameBit_preserved_of_operands (bit : EncodedBit (Frame.encoding (w + 1)))
    (separate : ∀ (role : Fin 2) (index : Fin w),
      ((words ports ⟨role.val, by omega⟩).fieldBit (Nat.le_succ w) index).wire ≠ bit.wire)
    (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    bit.get (step w ports state).2 = bit.get state.2 := by
  by_cases control : bit.wire = (ordinaryControls w ports).control.wire
  · rw [EncodedBit.eq_of_wire_eq bit (ordinaryControls w ports).control control]
    exact control_preserved w ports state
  by_cases work : bit.wire = (ordinaryControls w ports).work.wire
  · rw [EncodedBit.eq_of_wire_eq bit (ordinaryControls w ports).work work]
    exact work_preserved w ports state
  have outside : ∀ selected :
      Fin (MAU.ModularAddition.RuntimeModulus.encoding (w + 1)).width ⊕ Fin 2,
      picks w ports selected ≠ (RuntimeControlled.frameBit w (w + 1) bit).wire := by
    intro selected same
    rcases selected with native | flag
    · exact native_frameBit_outside w ports bit separate ⟨native, same⟩
    · have positions := congrArg Fin.val same
      fin_cases flag
      · apply control
        apply Fin.ext
        change (RuntimeWorkspace.encoding w).width +
          (ordinaryControls w ports).control.wire.val =
            (RuntimeWorkspace.encoding w).width + bit.wire.val at positions
        exact (Nat.add_left_cancel positions).symm
      · apply work
        apply Fin.ext
        change (RuntimeWorkspace.encoding w).width +
          (ordinaryControls w ports).work.wire.val =
            (RuntimeWorkspace.encoding w).width + bit.wire.val at positions
        exact (Nat.add_left_cancel positions).symm
  exact (subsystem w ports).full_step_other_read (source_total w)
    (RuntimeNative.target_total w (w + 1))
    (RuntimeControlled.frameBit w (w + 1) bit)
    (by rintro ⟨index, same⟩; exact outside (finSumFinEquiv.symm index) same)
    (fun label =>
      (if label.2.1 then
          MAU.ModularAddition.RuntimeModulus.arithmeticBody (w + 1) label.1 else label.1,
        label.2)) state

/-- The full third payload is unchanged, without initialization, bounds or high-bit assumptions. -/
lemma multiplier_word_preserved (state : RuntimeWorkspace.Data w × Frame.Raw (w + 1)) :
    ports.multiplier.value (step w ports state).2 = ports.multiplier.value state.2 := by
  apply Nat.FixedWidth.word_eq_of_testBit_eq
  intro index
  have actual := frameBit_preserved_of_operands w ports (ports.multiplier.bit (w + 1) index)
    (by
      intro role selected
      fin_cases role
      · exact WordPort.bit_ports_disjoint (w + 1) ports.source ports.multiplier
          ports.source_multiplier (Frame.Field.index (Nat.le_succ w) selected) index
      · exact WordPort.bit_ports_disjoint (w + 1) ports.target ports.multiplier
          ports.target_multiplier (Frame.Field.index (Nat.le_succ w) selected) index) state
  simpa only [WordPort.bit_get] using actual

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeAddition
