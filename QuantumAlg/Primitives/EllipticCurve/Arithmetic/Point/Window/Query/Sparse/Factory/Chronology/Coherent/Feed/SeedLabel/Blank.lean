/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Digit.Placement
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Support.Wires

/-! # Canonically cleared native source ports for every original scheduled width -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def clearedPointLabel {capacity : Nat} (input numerator : Fin (2 ^ capacity)) :=
  Seed.blank input numerator (false, (false, false)) (0, 0)

private def placed_seeded_flags_address {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity))
    (fields : Frame.Controls × Address) : ctx.register.Index :=
  Seed.basis physical (Seed.seeded physical input numerator fields.1 (fields.2, 0))

private def placed_blank_flags_address {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity))
    (fields : Frame.Controls × Address) : ctx.register.Index :=
  Seed.basis physical (Seed.blank input numerator fields.1 (fields.2, 0))

private lemma cleared_point_digit_zero (capacity : Nat)
    (stream : Fin 2) (width : Nat) (bound : width ≤ 15)
    (input numerator : Fin (2 ^ capacity)) (index : Fin (width + 1)) :
    (digitBit capacity stream width bound index).get
      (clearedPointLabel input numerator) = false := by
  refine Fin.cases ?_ ?_ index
  · change (streamBit capacity stream).get (clearedPointLabel input numerator) = false
    unfold streamBit
    split
    · simp only [pointBit_get, Frame.pointControlBit_get]
      rfl
    · simp only [pointBit_get, Frame.workBit_get]
      rfl
  · intro position
    let stored : Fin 15 := ⟨position.val, position.isLt.trans_le bound⟩
    change (addressBit capacity stored).get (clearedPointLabel input numerator) = false
    rw [addressBit_get]
    exact Nat.zero_testBit _

private instance clearedDimensionNeZero (dimension : ℕ+) : NeZero (dimension : Nat) :=
  ⟨Nat.ne_of_gt dimension.property⟩

private lemma cleared_point_wire_zero {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (positions : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (input numerator : Fin (2 ^ capacity)) (bit : Fin (width + 1)) :
    Seed.basis physical (clearedPointLabel input numerator) (ports.wires bit) = 0 := by
  apply Fin.ext
  rw [positions bit, placed_digit_get physical stream bound bit,
    cleared_point_digit_zero capacity stream width bound]
  rfl

private lemma cleared_point_bank_zero {params : Arithmetic.Sparse.Parameters}
    {capacity totalBits width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx totalBits (width + 1))
    (positions : ∀ bit, ports.wires bit =
      physical.windowPlacement.position ((digitBit capacity stream width bound bit).wire))
    (input numerator : Fin (2 ^ capacity)) :
    (bankCoordinates ports.wires ports.qubits
      (Seed.basis physical (clearedPointLabel input numerator))).1 = Partner.zeroBits (width + 1) :=
  (window_source_bank_zero_iff ports.wires ports.qubits _).mpr
    (cleared_point_wire_zero physical stream bound ports positions input numerator)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
