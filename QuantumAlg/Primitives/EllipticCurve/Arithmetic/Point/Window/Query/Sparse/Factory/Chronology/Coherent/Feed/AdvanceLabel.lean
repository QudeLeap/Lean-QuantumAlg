/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.DigitMatch
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Head.Column

/-! # The selected native Seed and feed consume exactly the current chronological source slice -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def fed_cleared_seed_bit_slice {params : Arithmetic.Sparse.Parameters}
    {capacity total width : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx total (width + 1))
    (positions : ∀ bit, ports.wires bit = physical.windowPlacement.position
      ((digitBit capacity stream width bound bit).wire))
    (input numerator : Fin (2 ^ capacity)) :=
  let flags : Frame.Controls := (false, (false, false))
  let cleared := clearedPointLabel input numerator
  let seeded := Seed.seeded physical input numerator flags (0, 0)
  let same := same_returned_measurement_digit physical stream bound ports seeded cleared
    positions (Seed.seeded_flags physical input numerator flags (0, 0)) rfl
  PLift.up (same.trans (cleared_point_bank_zero physical stream bound ports positions
    input numerator))

private def native_feed_consumes_cut
    {ctx : RuntimeCtx .quantum} {S : Register} {total active before later : Nat}
    (ports : Ports ctx total active)
    (coordinates : S.Index ≃ (Qubits (before + (active + later))).Index)
    (Reference : Register) (basis : ctx.register.Index)
    (reference : (S.prod Reference).Index) (original : S.Index) :=
  let entry : (ctx.register.prod (S.prod Reference)).Index := (basis, reference)
  let observe := actual_feed_selected_label ports coordinates Reference entry original
  let advance := selected_feed_advances_cut_label ports coordinates Reference entry original
  fun clear current => (PLift.up (observe current), PLift.up (advance clear current))

private def actual_cleared_feed_next_cut {params : Arithmetic.Sparse.Parameters}
    {capacity total width before later : Nat} {ctx : RuntimeCtx .quantum} {S : Register}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (bound : width ≤ 15) (ports : Ports ctx total (width + 1))
    (positions : ∀ bit, ports.wires bit = physical.windowPlacement.position
      ((digitBit capacity stream width bound bit).wire))
    (coordinates : S.Index ≃ (Qubits (before + (width + 1 + later))).Index)
    (Reference : Register)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index)
    (original : S.Index) (current : CutLabel coordinates before original reference.1) :=
  let seed := clearedSeededHeadBasis physical input numerator
  let clear := (fed_cleared_seed_bit_slice physical stream bound ports positions
    input numerator).down
  native_feed_consumes_cut ports coordinates Reference seed reference original clear current

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
