/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Sequence.Uniform.Step

/-! # Apply the same source feed at the actual internal Seed boundary -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma source_feed_at_seed_boundary {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} {S Rest : Register}
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    (environment : OracleModel.empty.Interpretation) (Reference : Register)
    (future : UnitaryOperator S) (tail : UnitaryOperator (Rest.prod Reference))
    {Record : Type} [Fintype Record]
    (state : State ctx (S.prod Reference) Record)
    (factor : state.applyUnitary (fun _ => sourcePreparationAction (ctx := ctx) Reference future) =
      ExecutionState.applyUnitary
        (state.applyUnitary (fun _ => referencePreparation (ctx := ctx) partition Reference))
        (fun _ => savedPreparation (ctx := ctx) partition Reference tail))
    (supported : ∀ record label, ¬ doubleZero ports partition Reference label →
      (state.block record).matrix label label = 0) :
    ExecutionState.applyUnitary
        (state.applyUnitary (fun _ => sourcePreparationAction (ctx := ctx) Reference future))
        (fun _ => selectedFeedOperator ports partition Reference) =
      ExecutionState.applyUnitary
        (state.applyUnitary (fun _ => UnitaryOperator.prodTensor
          ((preparation active ports).matrix environment) (1 : UnitaryOperator (S.prod Reference))))
        (fun _ => savedPreparation (ctx := ctx) partition Reference tail) := by
  let feed := selectedFeedOperator ports partition Reference
  let saved := savedPreparation (ctx := ctx) partition Reference tail
  let started := state.applyUnitary (fun _ => referencePreparation (ctx := ctx) partition Reference)
  have commute := state_unitary_commute started saved feed
    (window_source_feed_saved_commute ports partition Reference tail).symm
  have replaceFeed := window_source_prepared_feed_state ports partition environment Reference
    state supported
  exact (congrArg (fun value : State ctx (S.prod Reference) Record =>
    value.applyUnitary (fun _ => feed)) factor).trans
    (commute.trans (congrArg (fun value : State ctx (S.prod Reference) Record =>
      value.applyUnitary (fun _ => saved)) replaceFeed))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
