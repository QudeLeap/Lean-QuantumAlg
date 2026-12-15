/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Parallel
public import QuantumAlg.Components.Gates.ClassicalMask.Selector.Semantics
public import QuantumAlg.Core.Execution.Interpret
public import QuantumAlg.Core.Execution.Composition.Parallel
public import QuantumAlg.Core.Base.Tensor.Certified
import all QuantumAlg.Components.Gates.ClassicalMask.Parallel
import all QuantumAlg.Components.Gates.ClassicalMask.Selector.Semantics
import all QuantumAlg.Core.Execution.Composition.Laws

/-!
# Complete mixed-state execution of fixed parallel mask trees

The actual stored operand chooses one fixed native arm on each complete classical
block. The untouched reference remains tensor identity and the entire history
records every selected child path. Internal nodes use the actual service-aware
parallel interpreter: each child's full complement is retained, even for
correlated classical values, persistent hidden state and quantum references.
No input normalization, independence or support condition is required.
-/

namespace QuantumAlg.Gate.ClassicalMask.Tree

open Execution

noncomputable section

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

variable {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx left right : RuntimeCtx .quantum}

open scoped Classical in
/-- Empty syntax keeps every complete value and appends precisely its unique unit path. -/
lemma empty_execute
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((Tree.empty ctx).code oracles operations services).execute environment Reference state =
      state.mapClassical (fun entry => (entry.1, (entry.2.1, (entry.2.2, ())))) :=
  Circuit.execute_id environment state

open scoped Classical in
/-- One real stored operand controls its fixed X/identity on each full reference block. -/
lemma leaf_execute (input : Selector ctx) (wire : Fin ctx.systemCount)
    (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((Tree.leaf input wire qubit).code oracles operations services).execute
        environment Reference state =
      (state.applyUnitary fun entry => UnitaryOperator.prodTensor
        ((if input.isSet entry.1 then
          Gate.singleQubitAt ctx.quantumLayout oracles Gate.XOp wire qubit
          else UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix
            environment.quantum) (1 : UnitaryOperator Reference)).mapClassical
        (fun entry => (entry.1, (entry.2.1,
          (entry.2.2, input.selectedPath wire qubit oracles operations services entry.1)))) :=
  input.selector_execute wire qubit environment state

open scoped Classical in
/-- Both disjoint children preserve complete complements and rejoin their real full paths. -/
lemma pair_execute (separate : RuntimeCtx.StorageDisjoint left right)
    (first : Tree left) (second : Tree right)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State (left.disjointUnion right separate) Reference
      (services.HiddenState × History)) :
    ((Tree.pair separate first second).code oracles operations services).execute
        environment Reference state =
      let join := ClassicalOracleModel.ServiceJoin.rightEmpty services
      let afterLeft := serviceOutputLeft join
        ((Circuit.embed (allowAllocation := false)
          (ContextEmbedding.alongUnion left right separate)
          (first.code oracles operations services)).execute
            ⟨environment.quantum, join.interpretationLeft environment.classical⟩ Reference
            (serviceInputLeft join state))
      let afterRight := serviceOutputRight join
        ((Circuit.embed (allowAllocation := false)
          (ContextEmbedding.alongUnionRight left right separate)
          (second.code oracles operations .empty)).execute
            ⟨environment.quantum, join.interpretationRight environment.classical⟩ Reference
            (serviceInputRight join afterLeft))
      afterRight.mapClassical (fun record =>
        (record.1, (record.2.1, (record.2.2.1.1, (record.2.2.1.2, record.2.2.2))))) :=
  Circuit.circuit_execute_parallelQuantum (.rightEmpty services) separate
    (first.code oracles operations services) (second.code oracles operations .empty) Reference state

open scoped Classical in
/-- The complete tree retains the actual subnormalized input mass for any service and history. -/
public lemma code_execute_mass (tree : Tree ctx)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles operations
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    ((tree.code oracles operations services).execute environment Reference state).mass =
      state.mass :=
  Circuit.execute_mass _ environment Reference state

end

end QuantumAlg.Gate.ClassicalMask.Tree
