/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Lattice.Candidate.Power.Program
import all QuantumAlg.Components.Classical.Modular.NativePower.Runtime.Borrowed.Agreement

/-! # The actual stored modulus in an individual lattice candidate power check -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidatePowerMachine

open Execution ClassicalAlgorithms.Modular
open ClassicalRoutines.Modular.NativePower

noncomputable section

variable {model : ExecutionModel}
  {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width exponentWidth : Nat}

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Pay for the actual stored modulus power and the original comparison to the target. -/
def runtimeInto (refs : Refs ctx width exponentWidth) : Circuit model ctx ctx :=
  (Runtime.Borrowed.into (model := model) refs.modulus refs.generator refs.exponent refs.power).seq
    (BitWord.instruction (execution := model) (equalityOp refs))

/-- The actual power fold and target comparison record both chronological paths. -/
def runtimeStep (refs : Refs ctx width exponentWidth) (before : Store ctx) :
    Store ctx × (runtimeInto (model := model) refs).Path :=
  let power := Runtime.Borrowed.intoStep (model := model) refs.modulus refs.generator
    refs.exponent refs.power before
  let compared := BitWord.instructionStep (execution := model) (equalityOp refs) power.1
  (compared.1, (power.2, compared.2))

/-- Each actual candidate check acts by its complete bound record. -/
lemma runtimeInto_execute (refs : Refs ctx width exponentWidth) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (runtimeInto refs).execute environment Reference state =
      state.mapClassical (fun entry =>
        let checked := runtimeStep (model := model) refs entry.1
        (checked.1, (entry.2.1, (entry.2.2, checked.2)))) := by
  refine (Circuit.execute_seq_mapClassical (environment := environment) _ _
    (fun before =>
      let actual := Runtime.Borrowed.intoStep (model := model) refs.modulus refs.generator
        refs.exponent refs.power before.1
      ((actual.1, before.2), actual.2))
    (fun before =>
      let actual := BitWord.instructionStep (execution := model) (equalityOp refs) before.1
      ((actual.1, before.2), actual.2))
    (fun reference _history _ current =>
      Runtime.Borrowed.nativePower_into_execute refs.modulus refs.generator refs.exponent refs.power
        reference current)
    (fun reference _history _ current => BitWord.bitWord_instruction_execute
      (environment := environment) _ current)
    Reference state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- At the represented modulus the actual comparison has the entire original returned store. -/
lemma runtimeStep_store_agrees (spec : ModulusSpec width) (refs : Refs ctx width exponentWidth)
    (before : Store ctx) (modulusValue : (before.read refs.modulus).toNat = spec.modulus) :
    (runtimeStep (model := model) refs before).1 =
      (candidateStep (model := model) spec refs before).1 := by
  have represented : before.read refs.modulus = .unsignedWord spec.extendedWord := by
    generalize before.read refs.modulus = raw at modulusValue ⊢
    cases raw with
    | unsignedWord raw =>
      exact congrArg CShape.Value.unsignedWord (Fin.ext modulusValue)
  change ((Runtime.Borrowed.intoStep (model := model) refs.modulus refs.generator refs.exponent
    refs.power before).1).applyOp (equalityOp refs) =
      ((powerStep (model := model) spec refs before).1).applyOp (equalityOp refs)
  rw [powerStep, Runtime.Borrowed.into_store_agrees spec refs.modulus refs.generator
    refs.exponent refs.power before represented]

/-- The two original result writes bound all changes in the actual caller store. -/
lemma runtimeInto_callerFrame (refs : Refs ctx width exponentWidth) (before : Store ctx) :
    CallerFrame refs before (runtimeStep (model := model) refs before).1 := by
  intro shape other powerFree acceptedFree
  exact (Store.read_applyOp_of_not_mem_storageKeys _ (equalityOp refs) _ acceptedFree).trans
    (Runtime.Borrowed.nativePower_into_read_other (model := model) refs.modulus refs.generator
      refs.exponent refs.power before other powerFree)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.LatticeCandidatePowerMachine
