/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Construction
import all QuantumAlg.Core.Execution.Measurement.Cells.Inputs

/-!
# Exact actual input and sampled-word reads through allocation

The complete structural input read is transported through owned quantum
preparation, retained packed output and real measurement cells. Final result
allocation preserves those same modulus/base and sampled-word reads. No
mathematical input value replaces an actual runtime cell.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

/-- Every original read survives genuine source preparation and all retained-cell allocations. -/
lemma samplingInput_read_allocated {shape : CShape} (t width : Nat)
    (input : CInputRef (pre width) shape) (store : Store (pre width)) :
    (MeasurementCells.pushStore 2 t
      (Store.pushRetained
        (store.pushOwnedLayout (pre width).canonicalFreshKey (Sampling.Native.runtimeLayout t width)
          (pre width).canonicalFreshKey_fresh
          (Sampling.Native.Framed.preparationDisjoint (pre width) (pre_quantumWires width) t width))
        (prepared t width).canonicalFreshKey (.bits t)
        (prepared t width).canonicalFreshKey_fresh)).read (samplingInput t width input) =
      store.read input := by
  rw [samplingInput, MeasurementCells.read_pushStore_liftInput,
    Store.read_pushRetained_underRetained, Store.read_pushOwnedLayout_underOwnedLayout]

/-- The sampler reads precisely its actual packed phase result. -/
lemma samplingRun_result (t width : Nat) (record : (samplingRun t width).Record) :
    (samplingRun t width).result record = record.1.read (sampleRef t width) :=
  Sampling.Native.Framed.run_result (pre width) (pre_quantumWires width) t width record

/-- Final option allocation retains the same actual modulus word. -/
lemma modulusInput_read (t width : Nat) (store : Store (samplingPost t width)) :
    (store.pushRetained (resultKey t width) (outputShape t) (resultFresh t width)).read
      (modulusInput t width) = store.read (samplingInput t width (modulusSourceRef width)) :=
  Store.read_pushRetained_underRetained store _ _ _ _

/-- Final option allocation retains the same actual nominal base. -/
lemma baseInput_read (t width : Nat) (store : Store (samplingPost t width)) :
    (store.pushRetained (resultKey t width) (outputShape t) (resultFresh t width)).read
      (baseInput t width) = store.read (samplingInput t width (baseSourceRef width)) :=
  Store.read_pushRetained_underRetained store _ _ _ _

/-- Final option allocation retains the same measured and packed phase word. -/
lemma sampleInput_read (t width : Nat) (store : Store (samplingPost t width)) :
    (store.pushRetained (resultKey t width) (outputShape t) (resultFresh t width)).read
      (sampleInput t width) = store.read (sampleRef t width) :=
  Store.read_pushRetained_underRetained store _ _ _ _

/-- The final listing retains both caller inputs, all source cells and the actual option result. -/
lemma run_output_listing (t width : Nat) : (run t width).output.listing = (post t width).keys := rfl

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
