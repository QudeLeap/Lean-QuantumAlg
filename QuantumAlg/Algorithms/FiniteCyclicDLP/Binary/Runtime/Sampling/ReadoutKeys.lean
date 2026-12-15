/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Scope.Transport
import all QuantumAlg.Core.Execution.Measurement.Cells.Laws
import all QuantumAlg.Core.Execution.QubitReadouts

/-! # Actual readout destinations retain distinct keys through the whole lexical scope -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace

noncomputable section

universe u

variable (geometry : Geometry) (G : Type u) [Group G] [Fintype G] (capacity : Nat)

/-- The sample slots use distinct live cells across all wires and all selected rounds. -/
lemma sampleCell_keys_injective :
    Function.Injective (fun index : Fin capacity ×
      Fin (geometry.phaseWidth + geometry.phaseWidth) =>
      (sampleCell geometry G capacity index.1 index.2).key) := by
  intro left right same
  apply finProdFinEquiv.injective
  exact MeasurementCells.reference_key_injective (bankContext geometry G) 2
    (measurements geometry capacity) same

private lemma castOutput_key {ctx : RuntimeCtx .quantum} {left right : ℕ+}
    (same : left = right) (output : CWriteRef ctx (.finite left)) :
    (same ▸ output : CWriteRef ctx (.finite right)).key = output.key := by
  cases same
  rfl

/-- Renaming physical positions at an equal view never renames a writable readout cell. -/
lemma liftReadout_key {outer inner : RuntimeCtx .quantum} (transport : Transport outer inner)
    (wires : outer.quantumLayout.wires = inner.quantumLayout.wires) (item : ZReadout outer) :
    (liftReadout transport wires item).output.key = item.output.key := by
  unfold liftReadout
  exact (castOutput_key _ (transport.liftWrite item.output)).trans
    (transport.liftWrite_key item.output)

/-- The actual lifted measurements still write exactly those pairwise distinct result cells. -/
lemma lifted_sample_measurement_distinct {inner : RuntimeCtx .quantum}
    (transport : Transport (readoutContext geometry G capacity) inner)
    (wires : (readoutContext geometry G capacity).quantumLayout.wires =
      inner.quantumLayout.wires) :
    Function.Injective (fun index : Fin capacity ×
      Fin (geometry.phaseWidth + geometry.phaseWidth) =>
      (liftReadout transport wires (measureSample geometry G capacity index.1 index.2)).output.key)
      := by
  have written (index : Fin capacity × Fin (geometry.phaseWidth + geometry.phaseWidth)) :
      (liftReadout transport wires
        (measureSample geometry G capacity index.1 index.2)).output.key =
          (sampleCell geometry G capacity index.1 index.2).key := by
    rw [liftReadout_key, measureSample, QubitReadouts.readout_key]
  intro left right same
  exact sampleCell_keys_injective geometry G capacity ((written left).symm.trans
    (same.trans (written right)))

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
