/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Finish.Workspace.Record

/-! # Consecutive lexical exits retain one exact map of each complete record -/

namespace QuantumAlg.Execution.ClassicalWorkspace.AllocationSource

noncomputable section

private lemma cast_scope_register_chain {Record : Type} [Fintype Record]
    {R S T : Register} (first : R = S) (second : S = T) (state : ExecutionState Record R) :
    castScopeRegister second (castScopeRegister first state) =
      castScopeRegister (first.trans second) state := by
  cases first
  cases second
  rfl

private lemma compose_scope_record_moves {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
    {R S T : Register} (first : R = S) (second : S = T)
    (original : ExecutionState C R) (middle : ExecutionState D S) (output : ExecutionState E T)
    (start : C → D) (finish : D → E)
    {chooseMiddle : DecidableEq D} {chooseLast : DecidableEq E}
    (before : middle = @ExecutionState.mapClassical C D _ _ S chooseMiddle
      (castScopeRegister first original) start)
    (after : output = @ExecutionState.mapClassical D E _ _ T chooseLast
      (castScopeRegister second middle) finish) :
    output = @ExecutionState.mapClassical C E _ _ T chooseLast
      (castScopeRegister (first.trans second) original) (finish ∘ start) := by
  rw [after, before, @cast_classical_map C D _ _ chooseMiddle,
    cast_scope_register_chain]
  exact (@ExecutionState.executionState_mapClassical_comp C D _ _ T E _
    chooseMiddle chooseLast (castScopeRegister (first.trans second) original) start finish)

private lemma scope_mapClassical_without_cast {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (record : C → D)
    {decision : DecidableEq D} {output : ExecutionState D R}
    (same : output = @ExecutionState.mapClassical C D _ _ R decision state record) :
    output = @ExecutionState.mapClassical C D _ _ R decision
      (castScopeRegister (rfl : R = R) state) record :=
  same

private def scope_moves_from_laws {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
    {R S T : Register} {first : R = S} {second : S = T}
    {original : ExecutionState C R} {middle : ExecutionState D S} {output : ExecutionState E T}
    {start : C → D} {finish : D → E}
    {chooseMiddle : DecidableEq D} {chooseLast : DecidableEq E}
    (before : middle = @ExecutionState.mapClassical C D _ _ S chooseMiddle
      (castScopeRegister first original) start)
    (after : output = @ExecutionState.mapClassical D E _ _ T chooseLast
      (castScopeRegister second middle) finish) :=
  PLift.up (compose_scope_record_moves first second original middle output start finish
    before after)

end

end QuantumAlg.Execution.ClassicalWorkspace.AllocationSource
