/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Classical
import all QuantumAlg.Core.Execution.Instrument.Support
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Reference support through the actual allocation, paid table, and native unitary -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

noncomputable section

open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve.WindowTables ClassicalAlgorithms.Modular

namespace Query.Sparse.Source

/-- A genuine classical push retains every absent mathematical reference label. -/
private lemma actual_workspace_push_reference_supported {ctx : RuntimeCtx .quantum}
    (key : StorageKey) (shape : CShape) (fresh : key ∉ ctx.keys)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference History) (allowed : Reference.Index → Prop)
    (supported : ∀ record basis, ¬allowed basis.2 →
      (state.block record).matrix basis basis = 0) :
    ∀ record basis, ¬allowed basis.2 →
      ((state.pushWorkspace key shape fresh).block record).matrix basis basis = 0 := by
  intro result basis absent
  have action := State.state_pushWorkspace_as_mapClassical key shape fresh Reference state
  apply (congrArg (fun later : State (ctx.addWorkspace key shape fresh) Reference History =>
    (later.block result).matrix basis basis) action).trans
  exact classical_reference_support state _ allowed supported result basis absent

/-- All original terminal allocation records retain the same reference restriction. -/
private lemma actual_terminal_state_reference_supported {ctx : RuntimeCtx .quantum}
    (shapes : List CShape) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference History) (allowed : Reference.Index → Prop)
    (supported : ∀ record basis, ¬allowed basis.2 →
      (state.block record).matrix basis basis = 0) :
    ∀ record basis, ¬allowed basis.2 →
      ((AllocationSource.terminalStateFrom (Transport.id ctx) rfl Reference shapes state).block
        record).matrix basis basis = 0 := by
  refine AllocationSource.terminalState_allowed (Transport.id ctx) rfl Reference
    (fun {inner} _ current => ∀ record basis, ¬allowed basis.2 →
      (current.block record).matrix basis basis = 0) ?_ shapes state supported
  intro inner _ key shape fresh current kept
  exact actual_workspace_push_reference_supported key shape fresh Reference current allowed kept

/-- The real paid runtime table keeps every absent reference coordinate in every record. -/
private lemma actual_runtime_table_reference_supported {ctx : RuntimeCtx .quantum}
    {capacity count : Nat} (table : TableFrame ctx capacity (2 ^ count))
    (spec : ModulusSpec capacity) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (allowed : Reference.Index → Prop)
    (supported : ∀ record basis, ¬allowed basis.2 →
      (state.block record).matrix basis basis = 0) :
    ∀ record basis, ¬allowed basis.2 →
      (((table.runtimeCircuit (model := Call.Control.model services)).execute environment
        Reference state).block record).matrix basis basis = 0 := by
  intro result basis absent
  have action := table.runtimeCircuit_execute (model := Call.Control.model services)
    spec environment Reference state
  apply (congrArg (fun later : State ctx Reference
      (services.HiddenState × (History ×
        (table.runtimeCircuit (model := Call.Control.model services)).Path)) =>
    (later.block result).matrix basis basis) action).trans
  exact classical_reference_support state _ allowed supported result basis absent

/-- The original tensor identity is exactly the full local/reference matrix lift. -/
private lemma actual_local_unitary_reference_matrix {Local Reference : Register}
    (operator : UnitaryOperator Local) :
    (UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference) :
      HilbertOperator (Local.prod Reference)) =
      Instrument.referenceLift Reference (operator : HilbertOperator Local) := by
  ext row column
  rw [UnitaryOperator.unitaryOperator_prodTensor_apply]
  change (operator : HilbertOperator Local) row.1 column.1 *
      (1 : HilbertOperator Reference) row.2 column.2 =
    (operator : HilbertOperator Local) row.1 column.1 *
      (if row.2 = column.2 then 1 else 0)
  rw [Matrix.one_apply]

/-- Every real native Unit path preserves reference support, on the full input carrier. -/
private lemma actual_unitary_reference_supported
    {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
    {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceSupported (Circuit.unitary (allowAllocation := allowAllocation)
      (operations := operations) (classicalOracles := services) program) environment := by
  intro Reference allowed History _ state supported result basis absent
  rcases result with ⟨store, hidden, history, path⟩
  cases path
  have block := Circuit.execute_unitary_block_matrix (allowAllocation := allowAllocation)
    (quantumEnvironment := environment)
    state program store hidden history
  refine (congrFun (congrFun block basis) basis).trans ?_
  rw [actual_local_unitary_reference_matrix]
  exact Instrument.local_conjugation_support
    (program.matrix environment.quantum : HilbertOperator ctx.register)
    (state.block (store, (hidden, history))) allowed (supported (store, (hidden, history)))
    basis absent

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
