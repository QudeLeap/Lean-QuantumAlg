/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.ReadbackRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Following.Choice
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative

/-! # The selected paid row uses the exact read reference of the chronological row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (index : WindowIndex (Nat.add scalarWidth 4))

private lemma sparse_indexed_chosen_reference (row : ChronologicalPosition scalarWidth) :
    let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
    (retained_row_choice base capacity scalarWidth empty params within odd nontrivial
      position row).retained =
      chronologicalDivisionRead base capacity scalarWidth empty params within odd nontrivial
        row :=
  rfl

private lemma sparse_indexed_paid_readers_agree :
    let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
    let numerical := @chronologicalIndex (Nat.add scalarWidth 4) position
    let bank := chronologicalBankProgramData base capacity scalarWidth empty params
      within odd nontrivial numerical
    let choose := retained_row_choice base capacity scalarWidth empty params within
      odd nontrivial position
    let actual := retained_aligned_paid_read bank (Nat.add scalarWidth 4) choose
    let named := @sparsePaidRowValue base capacity scalarWidth empty params within odd nontrivial
    ∀ row store, actual row store = named row store :=
  let reference := @sparse_indexed_chosen_reference base capacity scalarWidth empty params
    within odd nontrivial index
  fun row store => congrArg (Store.read store) (reference row)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
