/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module

import all QuantumAlg.Components.Classical.CounterDispatch.Frame.Execution
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# The same complete framed record in the common circuit contract

The frame-specific equality and the common circuit equality retain identical
Store, service state, previous History and actual child Path. Their classical
pushforwards differ only in record tuple presentation and decision instances.
This bridge introduces neither a new execution nor a new record selection.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

/-- A real framed execution supplies the identical common complete-record equality. -/
lemma executesUnitaryRecord_to_circuit
    {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} (width : Nat)
    (child : Circuit (.quantum gates oracles operations services) ctx ctx false)
    (actualRecord : Store ctx → Store ctx × child.Path)
    (expected : UnitaryOperator ctx.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context ctx width) Reference (services.HiddenState × History))
    (actual : ExecutesUnitaryRecord width child actualRecord expected environment Reference state) :
    Circuit.ExecutesUnitaryRecord (body width child)
      (fun store =>
        let pieces := (placement ctx width).store store
        let result := actualRecord pieces.1
        ((placement ctx width).store.symm (result.1, pieces.2), result.2))
      expected environment Reference state := by
  unfold ExecutesUnitaryRecord at actual
  unfold Circuit.ExecutesUnitaryRecord Circuit.ExecutesStoreUnitaryRecord
  refine actual.trans ?_
  refine ExecutionState.executionState_mapClassical_congr
    (C := Store (context ctx width) × (services.HiddenState × History))
    (D := Store (context ctx width) × (services.HiddenState × (History × child.Path)))
    (R := Register.prod ctx.register Reference)
    (state.applyUnitary fun _ => UnitaryOperator.prodTensor expected
      (1 : UnitaryOperator Reference)) ?_
  funext entry
  rfl

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Frame
