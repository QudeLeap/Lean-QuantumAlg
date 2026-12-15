/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.FedDomain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands

/-! # The exact selected query column consumes paid row values at its chronological position -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables Window.Source
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def SelectedAffineFields {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) (fed : ctx.register.Index) : Prop :=
  ∃ flags : Frame.Controls, ∃ address : Address,
    fed = Seed.basis physical (Seed.seeded physical input numerator flags (address, 0)) ∧
      flags.2.1 = false

private lemma original_fed_row_from_coordinates {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth rowCount : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity rowCount)
    (witness : Input.Witness capacity scalarWidth)
    (offset : CShape.Value (PointEquality.RawPointShape capacity))
    (branch : originalCompleteBranch scalarWidth) (position : ChronologicalPosition scalarWidth)
    (large : FirstWindowLargeOrder witness) (legal : rawOffsetDomain witness offset)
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
    (fed : ctx.register.Index)
    (fields : let here := sparsePrefixAffine witness offset branch position.val
      SelectedAffineFields physical (coordinateWord witness.curve here.x)
        (coordinateWord witness.curve here.y) fed)
    (selected : ChronologicalDigitMatches physical branch position fed) :
    ChronologicalRowDomain physical table witness offset branch position record fed := by
  obtain ⟨flags, address, exactLabel, normal⟩ := fields
  exact (actual_fed_chronological_row_domain physical table witness offset branch position large
    legal good sameStream sameWidth record row flags address normal fed exactLabel selected).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
