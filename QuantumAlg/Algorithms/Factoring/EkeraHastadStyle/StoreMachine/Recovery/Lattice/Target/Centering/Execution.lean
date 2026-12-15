/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Target.Centering

/-!
# Full actual centered-target execution

The actual initialized comparison store feeds each original stored-bit branch.
Every selected arithmetic arm composes on the chronological store while the
whole original history and quantum-reference blocks remain present.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeTarget

open Execution
open ClassicalRoutines

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {kind : ProblemKind} {ctx : RuntimeCtx kind} {width : Nat}

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind}

/-- Scratch initialization and the four original comparison instructions preserve the full state. -/
lemma prepareInto_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (prepareInto refs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := prepareStep refs entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [prepareInto, prepareStep, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Actual complement and increment compose on the original full incoming execution state. -/
lemma negateInto_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (negateInto refs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := negateStep refs entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  simp only [negateInto, negateStep, Circuit.execute_seq,
    BitWord.bitWord_instruction_execute,
    State.mapHistory, ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The actual stored half comparison selects arithmetic in the full execution state. -/
lemma halfInto_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (halfInto refs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := halfStep refs entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_ifBitStoreRecord (writeInput refs.belowHalf) (negateInto refs)
    (BitWord.instruction (execution := model) (subOp refs refs.modulus refs.a))
    environment (negateStep refs)
    (BitWord.instructionStep (execution := model) (subOp refs refs.modulus refs.a))
    (fun reference {_} _ current => negateInto_execute refs reference current)
    (fun _ {_} _ current => BitWord.bitWord_instruction_execute (environment := environment) _
      current) Reference state

/-- The actual stored zero test selects arithmetic in the full execution state. -/
lemma finishInto_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (finishInto refs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := finishStep refs entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))) :=
  Circuit.execute_ifBitStoreRecord (writeInput refs.isZero)
    (BitWord.instruction (execution := model) (subOp refs refs.a refs.a)) (halfInto refs)
    environment (BitWord.instructionStep (execution := model) (subOp refs refs.a refs.a))
    (halfStep refs)
    (fun _ {_} _ current => BitWord.bitWord_instruction_execute (environment := environment) _
      current)
    (fun reference {_} _ current => halfInto_execute refs reference current) Reference state

/-- Actual stored comparisons feed the complete selected arithmetic in the original full state. -/
lemma centeredTargetInto_execute (refs : Refs ctx width) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (centeredTargetInto refs).execute environment Reference state = state.mapClassical (fun entry =>
      let actual := centeredTargetStep refs entry.1
      (actual.1, (entry.2.1, (entry.2.2, actual.2)))) := by
  refine (Circuit.execute_seq_mapClassical
    (environment := environment) (prepareInto refs) (finishInto refs)
    (fun before =>
      let actual := prepareStep refs before.1
      ((actual.1, before.2), actual.2))
    (fun before =>
      let actual := finishStep refs before.1
      ((actual.1, before.2), actual.2))
    (fun reference _history _ current => prepareInto_execute refs reference current)
    (fun reference _history _ current => finishInto_execute refs reference current)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeTarget
