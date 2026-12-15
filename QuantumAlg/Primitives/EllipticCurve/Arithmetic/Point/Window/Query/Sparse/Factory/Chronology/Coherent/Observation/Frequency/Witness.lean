/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReindexKernel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ResultTrace

/-! # Each reindexed measured outcome emits the frequency used to index it -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def physical_frequency_record {E Tag Frequency Mask : Type} [Finite Tag]
    (storage : E → Frequency) (record : Mask → Tag → E)
    (size : Tag ≃ Frequency) (injective : ∀ mask, Function.Injective (storage ∘ record mask))
    (result : Frequency × Mask) :=
  let atMask (mask : Mask) := storage ∘ record mask
  let index := stored_frequency_mask_equiv size atMask injective
  PLift.up (show storage (record (index.symm result).2 (index.symm result).1) = result.1
    from stored_frequency_mask_equiv_emitted size atMask injective result)

private def attach_readout_frequency {Original Returned Raw Mask : Type}
    [Fintype Original] [Fintype Returned] [Fintype Raw] [Fintype Mask]
    {R : Register} {state : ExecutionState Original R} {finish : ExecutionState Returned R}
    (kernel : AlignedMeasuredColumn (Outcome := Raw) state finish)
    (original : Original) {ctx : RuntimeCtx .quantum} {total : Nat}
    (store : Returned → Store ctx)
    (results : BitPosition total → CWriteRef ctx (.finite 2))
    (widths : List Nat) (tag : Raw ≃ WindowOutcomeBits widths × Mask)
    (size : WindowOutcomeBits widths ≃ (Fin (2 ^ total) × Fin (2 ^ total)))
    (coordinate : ∀ index : Fin widths.length, Fin (widths.get index) → BitPosition total)
    (trace : ∀ mask bits (index : Fin widths.length) (bit : Fin (widths.get index)),
      readRetainedBit results (store (kernel.kernel.record original (tag.symm (bits, mask))))
        (coordinate index bit) =
      tupleCoordinates (widths.get index) (outcomeBlockAt widths index bits) bit) :=
  let emitted (mask : Mask) (bits : WindowOutcomeBits widths) :=
    store (kernel.kernel.record original (tag.symm (bits, mask)))
  let own := actualStoredFrequencyMasks results widths emitted coordinate trace size
  rename_recorded_outcomes kernel.kernel (tag.trans own)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
