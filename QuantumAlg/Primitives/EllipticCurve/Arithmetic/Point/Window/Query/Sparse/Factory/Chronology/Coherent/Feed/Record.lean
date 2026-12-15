/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Column
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Sequence.Observation.Reference

/-! # The selected actual feed preserves the prepared record and places its exact pure ket -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local instance] Classical.decEq

private lemma selected_feed_pure_record {ctx : RuntimeCtx .quantum} {totalBits active : Nat}
    {S Rest : Register} (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)
    {Record : Type} [Fintype Record] (original : Record)
    (basis : (ctx.register.prod (S.prod Reference)).Index) :
    let before := NormalizedVector.ket (R := ctx.register.prod (S.prod Reference)) basis
    let after := NormalizedVector.ket (R := ctx.register.prod (S.prod Reference))
      (selectedFeedBasis ports partition Reference basis)
    (ExecutionState.ofValue original (DensityOperator.ofPure before)).applyUnitary
        (fun _ => selectedFeedOperator ports partition Reference) =
      ExecutionState.ofValue original (DensityOperator.ofPure after) := by
  intro before after
  have same : (selectedFeedOperator ports partition Reference).apply before = after := by
    apply NormalizedVector.ext
    intro row
    change (selectedFeedOperator ports partition Reference).applyVec
      (before : HilbertVector (ctx.register.prod (S.prod Reference))) row = after row
    exact congrArg (fun vector : HilbertVector (ctx.register.prod (S.prod Reference)) => vector row)
      (selected_feed_ket ports partition Reference basis)
  exact (window_source_applyUnitary_pure_record original before
    (selectedFeedOperator ports partition Reference)).trans
      (congrArg (fun vector => ExecutionState.ofValue original (DensityOperator.ofPure vector))
        same)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
