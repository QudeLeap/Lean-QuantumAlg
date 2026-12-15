/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
public import QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Outcome.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Scope
import all QuantumAlg.Components.Gates.ClassicalMask.Partition
import all QuantumAlg.Components.Gates.ClassicalMask.Selected
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-!
# Complete correction execution from the original binary outcome cells

The actual output references supply the one existing partition tree. The same
embedding and strict-scope equations preserve the original Store, persistent
service state, complete history, arbitrary reference and subnormalized mass.
-/

namespace QuantumAlg.Gate.ClassicalMask

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

/-- The actual fixed correction's selected operator on the complete original physical bank. -/
public def outcomeSelectedOperator {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key)) {oracles : OracleModel}
    (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  ownedViewOperator target.sliceView
    (embeddedSelectedOperator (outcomeTree target output distinct)
      (ContextEmbedding.alongPermutation (outcomePartition_covers target output distinct))
      environment (target.sliceView.store store))

/-- Every fixed-arm choice is retained in the actual original correction path. -/
public def outcomeSelectedPath {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) (store : Store ctx) :
    (outcomeCorrection target output distinct oracles operations services).Path :=
  embeddedSelectedPath (outcomeTree target output distinct)
    (ContextEmbedding.alongPermutation (outcomePartition_covers target output distinct))
    oracles operations services (target.sliceView.store store)

open scoped Classical in
/-- The actual correction scope retains the entire caller state and complete selected path. -/
public lemma outcomeCorrection_execute_selected
    {ctx : RuntimeCtx .quantum} {width : Nat}
    (target : OwnedTarget ctx width) (output : Fin width → CWriteRef ctx (.finite 2))
    (distinct : Function.Injective (fun index => (output index).key))
    (oracles : OracleModel) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (outcomeCorrection target output distinct oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        (outcomeSelectedOperator target output distinct environment.quantum entry.1)
        (1 : UnitaryOperator Reference)).mapClassical fun entry =>
          (entry.1, (entry.2.1,
            (entry.2.2, outcomeSelectedPath target output distinct oracles operations
              services entry.1))) := by
  let tree := outcomeTree target output distinct
  let body : Circuit (.quantum AlgorithmGate.model oracles operations services)
      target.slicedContext target.slicedContext false :=
    .embed (ContextEmbedding.alongPermutation
      (outcomePartition_covers target output distinct)) (tree.code oracles operations services)
  let operator : Store target.slicedContext → UnitaryOperator target.slicedContext.register :=
    embeddedSelectedOperator tree
      (ContextEmbedding.alongPermutation (outcomePartition_covers target output distinct))
      environment.quantum
  let path : Store target.slicedContext → body.Path :=
    embeddedSelectedPath tree
      (ContextEmbedding.alongPermutation (outcomePartition_covers target output distinct))
      oracles operations services
  have embedded (Ref : Register) {Past : Type} [Fintype Past]
      (initial : State target.slicedContext Ref (services.HiddenState × Past)) :
      body.execute environment Ref initial =
        (initial.applyUnitary fun entry => UnitaryOperator.prodTensor (operator entry.1)
          (1 : UnitaryOperator Ref)).mapClassical fun entry =>
            (entry.1, (entry.2.1, (entry.2.2, path entry.1))) :=
    Tree.embed_selected_record
      (ContextEmbedding.alongPermutation (outcomePartition_covers target output distinct))
      (tree.code oracles operations services)
      (Tree.selectedOperator environment.quantum tree)
      (Tree.selectedPath oracles operations tree services) environment
      (Tree.parallelMaskTree_execute_selected tree services environment) Ref initial
  refine (ownedView_selected_record target.sliceView body operator path
    environment embedded Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Gate.ClassicalMask
