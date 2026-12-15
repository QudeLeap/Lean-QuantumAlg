/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Row
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Address.Domain

/-! # The selected source basis and its real paid row satisfy the original Point column domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open ClassicalRoutines.EllipticCurve.WindowTables
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def actual_fed_chronological_row_domain {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth tableRows : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (legal : rawOffsetDomain witness offset)
    (good : originalFirstGoodEvent witness offset branch = true)
    (sameStream : physical.stream =
      (chronologicalStep (scalarWidth := scalarWidth) position).stream)
    (sameWidth : physical.width =
      (chronologicalStep (scalarWidth := scalarWidth) position).queryHighRemaining capacity +
        (chronologicalStep (scalarWidth := scalarWidth) position).queryLowWidth capacity)
    (record : Store ctx)
    (row : let index := chronologicalStep (scalarWidth := scalarWidth) position
      TableFrame.TableValue witness.curve table
        (signedRowPoint witness (index.stream.val != 0) (originalWindowTableIndex index)) record)
    (flags : Frame.Controls) (address : Address) (normal : flags.2.1 = false)
    (fed : ctx.register.Index)
    (basis : let here := sparsePrefixAffine witness offset branch position.val
      fed = Seed.basis physical (Seed.seeded physical (coordinateWord witness.curve here.x)
        (coordinateWord witness.curve here.y) flags (address, 0)))
    (digit : ChronologicalDigitMatches physical branch position fed) :=
  let initialized := chronological_seeded_basis_match physical witness offset branch position
    flags address normal
  let exactBasis := (congrArg (ChronologicalBasisMatches physical witness offset branch position)
    basis).mpr initialized
  PLift.up (chronological_domain_from_matched_row physical table witness large offset legal branch
    good position sameStream sameWidth record row fed digit exactBasis)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
