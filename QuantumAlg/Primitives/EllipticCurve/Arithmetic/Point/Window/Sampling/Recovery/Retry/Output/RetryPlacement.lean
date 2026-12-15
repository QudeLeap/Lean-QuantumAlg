/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization


/-! # The original offset loader's physical placement in the retained retry bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve

private def restart_word_layout {wordCount leftCount rightCount : Nat}
    (left : QuantumLayout leftCount) (right : QuantumLayout rightCount)
    (same : left.wires = right.wires) (words : Fin wordCount → Fin leftCount)
    (disjoint : Function.Injective words) :
    Σ positions : Fin wordCount ↪ Fin rightCount,
      PLift (∀ index, left.wire (words index) = right.wire (positions index)) :=
  let corresponding := positionsOfEqualWires left right same
  let positions : Fin wordCount ↪ Fin rightCount :=
    ⟨fun index => corresponding (words index), corresponding.injective.comp disjoint⟩
  ⟨positions, PLift.up fun index =>
    (wireAtCorrespondingPosition left right same (words index)).symm⟩

private def retry_start_word_wire (width : Nat) (index : Fin (Nat.add width width)) :
    Fin (encoding width).width :=
  ((Initialization.word width).bit index).wire

private def actual_retry_offset_placement
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) :=
  let physical := Factory.Prepared.layout capacity
  let bank := retryOwnedBank base capacity scalarWidth empty
  let matching := (retryOwnedBank_layout base capacity scalarWidth empty).symm
  let width := (encoding capacity).width
  let words := retry_start_word_wire capacity
  @restart_word_layout (Nat.add capacity capacity) width bank.count physical.toQuantum
    bank.layout matching words (Initialization.word_distinct capacity)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
