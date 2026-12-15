/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Record
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Program
import all QuantumAlg.Algorithms.Classical.Recovery.TerminalDecode.Runtime.Record
import all QuantumAlg.Algorithms.Classical.Endpoint
import all QuantumAlg.Components.Classical.TerminalDecode.Encoding
import all QuantumAlg.Components.Classical.TerminalDecode.Circuit
import all QuantumAlg.Core.Algorithm.AlgorithmRun
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.RelationalLaws
import all QuantumAlg.Core.Execution.Probability

/-! # Acceptance of the actual retained decoder under arbitrary caller correlations -/

namespace QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode.Runtime

open ClassicalAlgorithms.TerminalDecode
open ClassicalRoutines.TerminalDecode
open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- Interpret the input bit string using its initially stored bit-order flag. -/
public def acceptsInput (width : Nat) (store : Store (Pre width))
    (result : CShape.Value (.unsignedWord width)) : Prop :=
  result.toNat = (eval (decodeInput (storedOrder (store.read (flag width)).toBool)
    (store.read (source width)))).val

private def record (width : Nat) (entry : Store (Pre width) × model.HiddenState) :
    (uniformAlgorithm width).run.Record :=
  let result := step width entry.1
  (result.1, (entry.2, (entry.1, result.2)))

private lemma execution_eq_map (width : Nat) (environment : model.Environment)
    (Reference : Register) (state : ExecutionState (Store (Pre width) × model.HiddenState)
      (Register.prod (Pre width).register Reference)) :
    (uniformAlgorithm width).run.execute environment Reference state =
      state.mapClassical (record width) := by
  refine (Standard.run_execute (operations := BitWord.model) (services := .empty)
    (inputShape := RuntimeInput width) (outputShape := .unsignedWord width)
    (code width) environment Reference state).trans ?_
  refine (code_execute width (environment := environment) (History := Store (Pre width))
    Reference _).trans ?_
  erw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma relational_distribution (width : Nat) (environment : model.Environment)
    {Reference : Register} (input : OracleInput .empty (Pre width) Reference) :
    (uniformAlgorithm width).relationalDistribution environment input =
      (input.state.toPMF input.normalized).map
        (fun entry => (entry.1, (step width entry.1).1.read (readOutput width))) := by
  change (uniformAlgorithm width).run.relationalDistribution environment input = _
  have mapped := AlgorithmRun.relationalDistribution_eq_map_of_block_mass
    (uniformAlgorithm width).run environment input (record width) (by
      intro result
      rw [execution_eq_map])
  rw [mapped]
  refine congrArg (fun read => (input.state.toPMF input.normalized).map read) ?_
  funext entry
  refine Prod.ext rfl ?_
  exact Standard.run_result (operations := BitWord.model) (services := .empty)
    (inputShape := RuntimeInput width) (outputShape := .unsignedWord width)
    (code width) (record width entry)

/-- The immutable decoder has exact probability-one correctness for both orders. -/
lemma success (width : Nat) (environment : model.Environment)
    {Reference : Register} (input : OracleInput .empty (Pre width) Reference) :
    (1 : ENNReal) ≤ ((uniformAlgorithm width).relationalDistribution
      environment input).toOuterMeasure {pair | acceptsInput width pair.1 pair.2} := by
  rw [relational_distribution]
  apply le_of_eq
  symm
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro pair supported
  obtain ⟨entry, _inputSupported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  exact step_result width entry.1

end

end QuantumAlg.ClassicalEndpoints.Recovery.TerminalDecode.Runtime
