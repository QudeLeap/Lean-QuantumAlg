/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Measurement.Cells.Framing
import all QuantumAlg.Core.Execution.Circuit.Size.Composition

/-! # Static size of actual framed retained allocations -/

namespace QuantumAlg.Execution.MeasurementCells

/-- The actual framed sequence stores one retain and one sequencing node per cell. -/
lemma allocateFramed_size {model : ExecutionModel} (ctx frame : RuntimeCtx model.kind)
    (dimension : ℕ+) (count : Nat)
    (disjoint : RuntimeCtx.StorageDisjoint (context ctx dimension count) frame) :
    (allocateFramed (model := model) ctx frame dimension count disjoint).size = 2 * count + 1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      let current := context ctx dimension count
      let separate := retained_disjoint current.canonicalFreshKey (.finite dimension)
        current.canonicalFreshKey_fresh disjoint
      have sizeStep : (allocateFramed (model := model) ctx frame dimension (count + 1)
          disjoint).size =
          1 + (allocateFramed (model := model) ctx frame dimension count separate).size + 1 :=
        rfl
      have previous :
          (allocateFramed (model := model) ctx frame dimension count separate).size =
            2 * count + 1 :=
        ih separate
      omega

end QuantumAlg.Execution.MeasurementCells
