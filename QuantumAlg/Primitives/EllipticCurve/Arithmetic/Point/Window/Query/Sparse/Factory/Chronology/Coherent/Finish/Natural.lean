/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Classical.Pushforward.Unitary
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish

/-! # A reference action commutes with the same true suffix and its complete record transport -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

private abbrev referenceAction {ctx : RuntimeCtx .quantum} {Reference : Register}
    (operator : UnitaryOperator Reference) :=
  UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator

private lemma map_history_reference_action {ctx : RuntimeCtx .quantum}
    {Reference : Register} {Old New : Type} [Fintype Old] [Fintype New]
    (state : State ctx Reference Old) (map : Old → New) (operator : UnitaryOperator Reference) :
    State.mapHistory (state.applyUnitary (fun _ => referenceAction (ctx := ctx) operator)) map =
      (state.mapHistory map).applyUnitary (fun _ => referenceAction (ctx := ctx) operator) := by
  dsimp only [State.mapHistory]
  exact (ExecutionState.applyUnitary_mapClassical_instances state
    (fun key => (key.1, map key.2)) (fun _ => referenceAction (ctx := ctx) operator)).symm

private lemma mapped_history_of_reference_action {ctx : RuntimeCtx .quantum}
    {Reference : Register} {Old New : Type} [Fintype Old] [Fintype New]
    (original acted : State ctx Reference Old) (map : Old → New)
    (operator : UnitaryOperator Reference)
    (commutes : acted = original.applyUnitary (fun _ => referenceAction (ctx := ctx) operator)) :
    acted.mapHistory map =
      (original.mapHistory map).applyUnitary (fun _ => referenceAction (ctx := ctx) operator) := by
  exact (congrArg (fun state => State.mapHistory state map) commutes).trans
    (map_history_reference_action original map operator)

private lemma finishCommonColumn_reference_action
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (rotated : State ctx Reference (services.HiddenState × (History × Unit)))
    (operator : UnitaryOperator Reference) :
    finishCommonColumn column environment Reference
      (rotated.applyUnitary (fun _ => referenceAction (ctx := ctx) operator)) =
      (finishCommonColumn column environment Reference rotated).applyUnitary
        (fun _ => referenceAction (ctx := ctx) operator) := by
  let shape := column.common_chain_seed_h_tail_operational (services := services)
  let map := WindowProgramData.common_boundary_history_map
    (Hidden := services.HiddenState) (History := History) shape.path
  have commute := column.commonChainAfterHCode_reference_natural (services := services)
    environment Reference operator rotated
  exact mapped_history_of_reference_action _ _ map operator commute

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
