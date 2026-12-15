/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Natural

/-! # Reference transport across an actual measured suffix with its unchanged record groups -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private lemma grouped_history_reference_action {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Hidden History First Last : Type}
    [Fintype Hidden] [Fintype History] [Fintype First] [Fintype Last]
    (state : State ctx Reference (Hidden × ((History × First) × Last)))
    (operator : UnitaryOperator Reference) :
    State.associateSequenceHistory
        (state.applyUnitary (fun _ => referenceAction (ctx := ctx) operator)) =
      (State.associateSequenceHistory state).applyUnitary
        (fun _ => referenceAction (ctx := ctx) operator) :=
  map_history_reference_action (ctx := ctx) state
    (fun entry => (entry.1, (entry.2.1.1, (entry.2.1.2, entry.2.2)))) operator

variable {ctx : RuntimeCtx .quantum}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  (first point last : Circuit (.quantum AlgorithmGate.model .empty operations services)
    ctx ctx true)
  (environment : (ExecutionModel.quantum AlgorithmGate.model .empty operations
    services).Environment)
  (Reference : Register) {History : Type} [Fintype History]

private def completeWindowReadout
    (pointOutput : State ctx Reference
      (services.HiddenState × ((History × first.Path) × point.Path))) :
    State ctx Reference
      (services.HiddenState × (History × (first.Path × (point.Path × last.Path)))) :=
  State.associateSequenceHistory
    (State.associateSequenceHistory (last.execute environment Reference pointOutput))

private lemma complete_window_readout_reference_action
    (natural : ReferenceNatural last environment)
    (operator : UnitaryOperator Reference)
    (pointOutput : State ctx Reference
      (services.HiddenState × ((History × first.Path) × point.Path))) :
    completeWindowReadout first point last environment Reference
      (pointOutput.applyUnitary (fun _ => referenceAction operator)) =
      (completeWindowReadout first point last environment Reference pointOutput).applyUnitary
        (fun _ => referenceAction operator) := by
  let measured := last.execute environment Reference pointOutput
  let group (current : State ctx Reference
      (services.HiddenState × (((History × first.Path) × point.Path) × last.Path))) :=
    State.associateSequenceHistory current
  let groupOuter (current : State ctx Reference
      (services.HiddenState × ((History × first.Path) × (point.Path × last.Path)))) :=
    State.associateSequenceHistory current
  have read := natural Reference operator pointOutput
  have inner := grouped_history_reference_action measured operator
  have outer := grouped_history_reference_action (group measured) operator
  exact ((congrArg (groupOuter ∘ group) read).trans (congrArg groupOuter inner)).trans outer

private lemma complete_window_readout_actual
    (state : State ctx Reference (services.HiddenState × History)) :
    completeWindowReadout first point last environment Reference
        (point.execute environment Reference (first.execute environment Reference state)) =
      (first.seq (point.seq last)).execute environment Reference state := by
  let reset := first.execute environment Reference state
  have inner := Circuit.execute_seq_associateSequenceHistory point last environment Reference
    reset
  have outer := Circuit.execute_seq_associateSequenceHistory first (point.seq last)
    environment Reference state
  let group (current : State ctx Reference
      (services.HiddenState × ((History × first.Path) × (point.Path × last.Path)))) :=
    State.associateSequenceHistory current
  exact ((congrArg group inner).symm.trans outer.symm)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
