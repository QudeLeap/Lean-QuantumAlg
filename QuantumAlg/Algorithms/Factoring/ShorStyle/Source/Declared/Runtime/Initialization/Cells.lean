/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation

/-! # Measurement-cell allocation preserves the physical zero label -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

open Execution

lemma cells_basis_zero (ctx : RuntimeCtx .quantum)
    (dimension : ℕ+) (count : Nat) :
    MeasurementCells.basisEquiv ctx dimension count ctx.quantumLayout.zeroLabel =
      (MeasurementCells.context ctx dimension count).quantumLayout.zeroLabel := by
  induction count with
  | zero => rfl
  | succ count induction => exact induction

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
