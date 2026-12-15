/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Readout

/-! # Physical after-H children and real inverse records pull back a full effect -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private lemma grouped_history_pullback {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Hidden History First Last : Type}
    [Fintype Hidden] [Fintype History] [Fintype First] [Fintype Last] :
    PullsBack (State.associateSequenceHistory
      (ctx := ctx) (Reference := Reference) (Hidden := Hidden) (History := History)
      (First := First) (Second := Last)) :=
  pullsBack_history (ctx := ctx) (Reference := Reference)
    (fun entry : Hidden × ((History × First) × Last) =>
      (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2))))

private lemma complete_window_readout_pullback
    {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    (first point last : Circuit (.quantum AlgorithmGate.model .empty operations services)
      ctx ctx true)
    (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
      services).Environment)
    (Reference : Register) {History : Type} [Fintype History] :
    PullsBack (completeWindowReadout first point last environment Reference
      (History := History)) := by
  let H := History × first.Path
  let hidden := services.HiddenState
  have observe := pullsBack_circuit last environment Reference (History := H × point.Path)
  have firstMap := grouped_history_pullback (ctx := ctx) (Reference := Reference)
    (Hidden := hidden) (History := H) (First := point.Path) (Last := last.Path)
  have lastMap := grouped_history_pullback (ctx := ctx) (Reference := Reference)
    (Hidden := hidden) (History := History) (First := first.Path)
    (Last := point.Path × last.Path)
  intro effects
  obtain ⟨descending, outer⟩ := lastMap effects
  obtain ⟨unassociated, inner⟩ := firstMap descending
  obtain ⟨pulled, measured⟩ := observe unassociated
  exact ⟨pulled, fun input =>
    (outer (State.associateSequenceHistory (last.execute environment Reference input))).trans
      ((inner (last.execute environment Reference input)).trans (measured input))⟩

private lemma complete_point_column_pullback
    {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
    (column : WindowProgramData params capacity high low ctx bounded)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History] :
    PullsBack (finishCommonColumn column environment Reference (History := History)) := by
  let suffix := column.commonChainAfterHCode (services := services)
  let shape := column.common_chain_seed_h_tail_operational (services := services)
  let relabel (history : services.HiddenState × ((History × Unit) × suffix.Path)) :=
    (history.1, (history.2.1.1, shape.path.symm (history.2.1.2, ((), history.2.2))))
  have physical := pullsBack_circuit suffix environment Reference (History := History × Unit)
  have grouped := pullsBack_history (ctx := ctx) (Reference := Reference) relabel
  intro effects
  obtain ⟨after, outer⟩ := grouped effects
  obtain ⟨pulled, inner⟩ := physical after
  exact ⟨pulled, fun input => (outer (suffix.execute environment Reference input)).trans
    (inner input)⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
