/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Storage
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Fixed

/-! # The actual split-mask allocator keeps the query targets and parity cells distinct -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Storage.Frame

open Execution ClassicalWorkspace

variable {ctx : RuntimeCtx .quantum} {queryWidth resetWidth parityCount : Nat}
  (cells : Cells ctx (shapes (.split queryWidth resetWidth) parityCount))
    (distinct : cells.Distinct)

private lemma ofCells_split_parityRole (index : Fin parityCount) :
    ((ofCells (.split queryWidth resetWidth) cells distinct).parity index).role = .workspace := by
  change (parityOfCells (.split queryWidth resetWidth) cells index).role = .workspace
  unfold parityOfCells
  rw [castWrite_role]
  exact workspaceCells_refAt_role _ _ _

private lemma ofCells_split_query_output_outside_mask (within : queryWidth ≤ resetWidth)
    (index : Fin queryWidth) :
    ((ofCells (.split queryWidth resetWidth) cells distinct).queryOutput within index).key ≠
      (ofCells (.split queryWidth resetWidth) cells distinct).queryMask.key := by
  intro same
  simp only [queryOutput, ofCells, outputOfCells, queryMaskOfCells, castWrite_key] at same
  have indices := refAt_key_injective
    (cellShape (.split queryWidth resetWidth) parityCount) cells distinct same
  have values := congrArg
    (fun index : Fin (cellCount (.split queryWidth resetWidth) parityCount) => index.val) indices
  change index.val = resetWidth + parityCount + 2 at values
  have inside := index.isLt
  omega

end Sampling.Storage.Frame
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
