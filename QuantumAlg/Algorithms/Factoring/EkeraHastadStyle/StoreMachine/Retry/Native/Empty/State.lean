/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty
import all QuantumAlg.Core.Execution.Classical.Support
import all QuantumAlg.Core.Execution.MarginalLaws
import all QuantumAlg.Core.Execution.SelectionAll.Reference
import all QuantumAlg.Core.Execution.State.Readout
import all QuantumAlg.Core.Execution.State.Requirement

/-! # Joint input and Reference state of the actual empty recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeFiniteRetry

noncomputable section

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment}

open Execution

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (N : Nat)

private lemma zero_outputState {Reference : Register}
    (input : Execution.OracleInput .empty base Reference) :
    ((NativeRetryEmpty.run base N).finalState environment Reference input.state).mapClassical
        (NativeRetryEmpty.run base N).output.eval =
      input.state.mapClassical
        (fun _ => (.optionNone : (LatticeBatchRecoveryOutput.OutputShape N).Value)) := by
  let record : Store base × ClassicalOracleModel.empty.HiddenState →
      (NativeRetryEmpty.run base N).Record := fun entry =>
    (entry.1.pushRetained base.canonicalFreshKey (LatticeBatchRecoveryOutput.OutputShape N)
      base.canonicalFreshKey_fresh, (entry.2, (entry.1, ())))
  have actual : (NativeRetryEmpty.run base N).execute environment Reference input.state =
      input.state.mapClassical record := by
    refine (NativeRetryEmpty.run_execute base N input.state).trans ?_
    congr 1
    exact Subsingleton.elim _ _
  rw [AlgorithmRun.finalState_readout, actual,
    ExecutionState.executionState_mapClassical_comp]
  exact congrArg
    (fun read : Store base × ClassicalOracleModel.empty.HiddenState →
        (LatticeBatchRecoveryOutput.OutputShape N).Value =>
      input.state.mapClassical read)
    (funext fun entry => NativeRetryEmpty.run_output base N entry.1)

private lemma zero_output_statePromise {Reference : Register}
    (input : Execution.OracleInput .empty base Reference)
    (value : (LatticeBatchRecoveryOutput.OutputShape N).Value) :
    (StatePromise.mixed input.caller.state.quantumMarginal
      ((ExecutionState.quantumMarginal_mass input.caller.state).trans
        input.caller.normalized)).Holds
      ((((NativeRetryEmpty.run base N).finalState environment Reference input.state).mapClassical
        (NativeRetryEmpty.run base N).output.eval).block value) := by
  change ((((NativeRetryEmpty.run base N).finalState environment Reference input.state).mapClassical
      (NativeRetryEmpty.run base N).output.eval).block value).matrix =
    (((((NativeRetryEmpty.run base N).finalState environment Reference input.state).mapClassical
      (NativeRetryEmpty.run base N).output.eval).block value).mass : ℝ) •
        input.caller.state.quantumMarginal.matrix
  rw [OracleInput.oracleInput_caller_quantumMarginal, zero_outputState]
  by_cases empty : value = .optionNone
  · subst value
    rw [ExecutionState.executionState_mapClassical_const_block]
    change input.state.quantumMarginal.matrix =
      input.state.quantumMarginal.mass • input.state.quantumMarginal.matrix
    rw [(ExecutionState.quantumMarginal_mass input.state).trans input.normalized]
    simp only [one_smul]
  · have absent :
        (input.state.mapClassical
          (fun _ => (.optionNone : (LatticeBatchRecoveryOutput.OutputShape N).Value))).block value =
            DensityOperator.zero _ := by
      apply DensityOperator.ext
      rw [ExecutionState.mapClassical_block_matrix]
      simp only [Ne.symm empty, ite_false, Finset.sum_const_zero, DensityOperator.zero_matrix]
    rw [absent]
    exact StatePromise.holds_zero (.mixed input.state.quantumMarginal
      ((ExecutionState.quantumMarginal_mass input.state).trans input.normalized))

private def zeroStateRequirement : StateRequirement base (NativeRetryEmpty.context base N) :=
  .jointReference Finset.univ
    (.read (.storage (NativeRetryEmpty.resultRef base N).toCStorageRef))
    (fun Reference input _ => .mixed
      (DensityOperator.observeSelectionWithReference
        (NativeRetryEmpty.context base N).quantumLayout Finset.univ Reference
        input.state.quantumMarginal)
      ((DensityOperator.observeSelectionWithReference_mass
        (NativeRetryEmpty.context base N).quantumLayout Finset.univ Reference
        input.state.quantumMarginal).trans
          ((ExecutionState.quantumMarginal_mass input.state).trans input.normalized)))

private lemma zero_stateRequirement_holds {Reference : Register}
    (input : Execution.OracleInput .empty base Reference) :
    (zeroStateRequirement base N).Holds input.caller
      ((NativeRetryEmpty.run base N).finalState environment Reference input.state) :=
  fun value => StatePromise.mixed_fullSelection
    (NativeRetryEmpty.context base N).quantumLayout Reference input.caller.state.quantumMarginal
    ((ExecutionState.quantumMarginal_mass input.caller.state).trans input.caller.normalized)
    _ (zero_output_statePromise base N input value)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeFiniteRetry
