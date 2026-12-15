/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.CounterDispatch.Frame
import all QuantumAlg.Components.Classical.CounterDispatch.Frame.Unitary
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary

/-!
# Complete execution of a unitary child inside the classical dispatch frame

The three actual classical cells remain in the caller Store and every child
record remains in History. A constant quantum action on the supported input
blocks commutes with this placement, including an arbitrary external Reference.
The statement is independent of the child's internal syntax and arithmetic.
-/

namespace QuantumAlg.ClassicalRoutines.CounterDispatch.Frame

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

open Execution

variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- Complete execution equality, including the actual classical frame and child record. -/
def ExecutesUnitaryRecord (width : Nat)
    (child : Circuit (.quantum gates oracles operations services) ctx ctx false)
    (actualRecord : Store ctx → Store ctx × child.Path)
    (expected : UnitaryOperator ctx.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context ctx width) Reference (services.HiddenState × History)) : Prop :=
  (body width child).execute environment Reference state =
    (state.applyUnitary fun _ => UnitaryOperator.prodTensor expected
      (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
        let pieces := (placement ctx width).store entry.1
        let actual := actualRecord pieces.1
        ((placement ctx width).store.symm (actual.1, pieces.2),
          (entry.2.1, (entry.2.2, actual.2))))

/-- The real framed child retains its complete record and its original full quantum action. -/
lemma body_execute_unitary_record (width : Nat)
    (child : Circuit (.quantum gates oracles operations services) ctx ctx false)
    (actualRecord : Store ctx → Store ctx × child.Path)
    (actualOperator : Store ctx → UnitaryOperator ctx.register)
    (expected : UnitaryOperator ctx.register)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (childEquation : ∀ (Reference : Register) {History : Type} [Fintype History]
      (state : State ctx Reference (services.HiddenState × History)),
      child.execute environment Reference state =
        (state.applyUnitary fun entry => UnitaryOperator.prodTensor (actualOperator entry.1)
          (1 : UnitaryOperator Reference)).mapClassical (fun entry =>
            let actual := actualRecord entry.1
            (actual.1, (entry.2.1, (entry.2.2, actual.2)))))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (context ctx width) Reference (services.HiddenState × History))
    (same : ∀ entry, 0 < (state.block entry).mass →
      actualOperator (((placement ctx width).store entry.1).1) = expected) :
    ExecutesUnitaryRecord width child actualRecord expected environment Reference state := by
  unfold ExecutesUnitaryRecord
  have actual := ContextEmbedding.unitary_record_execute
    (model := .quantum gates oracles operations services)
    (localCtx := ctx) (caller := context ctx width) (placement ctx width)
    child actualRecord actualOperator expected environment childEquation Reference state same
  have aligned := congrArg
    (fun operator : UnitaryOperator (Register.prod ctx.register Reference) =>
      (state.applyUnitary fun _ => operator).mapClassical (fun entry =>
        let pieces := (placement ctx width).store entry.1
        let result := actualRecord pieces.1
        ((placement ctx width).store.symm (result.1, pieces.2),
          (entry.2.1, (entry.2.2, result.2)))))
    (reference_unitary (ctx := ctx) width Reference expected)
  exact actual.trans aligned

end

end QuantumAlg.ClassicalRoutines.CounterDispatch.Frame
