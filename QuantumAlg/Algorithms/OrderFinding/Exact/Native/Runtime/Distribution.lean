/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Runtime.Execution
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Distribution
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.SourceSupport
import all QuantumAlg.Algorithms.OrderFinding.Exact.Native.Predicate
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Validity

/-! # The exact Born law and dyadic support of the borrowed-input phase word -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime

open Execution
open ShorSourceJoint.SourceRuntimeEndpoint (pre pre_quantumWires HasSourceInputs)

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

private abbrev decodeStep (t width : Nat) (store : Store (samplePost t width)) :=
  ClassicalRoutines.TerminalDecode.retainedStep (model := Sampling.Native.Framed.model t width)
    (samplePost t width) t .bigEndian (sampleRef t width)
    (resultKey t width) (resultFresh t width) store

private def decodeRecord (t width : Nat)
    (record : (sampleRun t width).Record) : (run t width).Record :=
  ((decodeStep t width record.1).1,
    (record.2.1, (record.2.2.1, (record.2.2.2, (decodeStep t width record.1).2))))

/-- The retained classical decoder maps complete source records, including quantum blocks. -/
private lemma runtimeExact_execute_eq_map (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment) (Reference : Register)
    (state : ExecutionState (Store (pre width) × (Sampling.Native.Framed.model t width).HiddenState)
      ((pre width).register.prod Reference)) :
    (run t width).execute environment Reference state =
      ((sampleRun t width).execute environment Reference state).mapClassical
        (decodeRecord t width) := by
  refine (Circuit.execute_seq_retained_mapClassical_tail
    (model := Sampling.Native.Framed.model t width)
    (resultKey t width) (.unsignedWord t) (resultFresh t width)
    (sampleRun t width).code (decoder t width) environment
    (fun entry => (((decodeStep t width entry.1).1, entry.2), (decodeStep t width entry.1).2))
    (ClassicalRoutines.TerminalDecode.terminalDecode_routine_execute
      (model := Sampling.Native.Framed.model t width) (environment := environment)
      (samplePost t width) t .bigEndian (sampleRef t width)
      (resultKey t width) (resultFresh t width)) Reference
    (state.mapClassical (fun value => (value.1, (value.2, value.1))))).trans ?_
  exact congrArg (fun decision : DecidableEq (run t width).Record =>
    @ExecutionState.mapClassical (sampleRun t width).Record (run t width).Record _ _
      ((samplePost t width).register.prod Reference) decision
      ((sampleRun t width).execute environment Reference state)
      (decodeRecord t width))
    (Subsingleton.elim _ _)

/-- The output of the actual addressed bit decoder is the original unsigned phase index. -/
private lemma runtimeExact_decoded_result (t width : Nat) (record : (sampleRun t width).Record) :
    (run t width).result (decodeRecord t width record) =
      decodedValue ((sampleRun t width).result record) := by
  let output := ClassicalRoutines.TerminalDecode.resultRef (samplePost t width) t
    (resultKey t width) (resultFresh t width)
  change (decodeStep t width record.1).1.read output =
    decodedValue (record.1.read (sampleRef t width))
  have decoded := ClassicalRoutines.TerminalDecode.terminalDecode_retainedStep_read_output
    (model := Sampling.Native.Framed.model t width) (samplePost t width) t
    .bigEndian (sampleRef t width) (resultKey t width) (resultFresh t width) record.1
  change ClassicalRoutines.TerminalDecode.decodeOutput
    ((decodeStep t width record.1).1.read output) = _ at decoded
  cases bitsRead : record.1.read (sampleRef t width) with
  | bits bits =>
      rw [bitsRead] at decoded
      cases resultRead : (decodeStep t width record.1).1.read output with
      | unsignedWord word =>
          rw [resultRead] at decoded
          have same : word = ClassicalAlgorithms.TerminalDecode.fullRegisterIndex bits := by
            simpa [ClassicalRoutines.TerminalDecode.decodeOutput,
              ClassicalRoutines.TerminalDecode.decodeInput,
              ClassicalAlgorithms.TerminalDecode.fullRegisterIndex] using decoded
          simp only [decodedValue, same]

/-- Readout of the actual runtime candidate is the original decoded source Born distribution. -/
lemma runtimeExact_outputDistribution_eq {N x t width : Nat}
    (access : ModExpOracleAccess N x t width) {Reference : Register}
    (input : OracleInput (Sampling.Native.Framed.model t width).classicalOracles
      (pre width) Reference) :
    (run t width).outputDistribution (Sampling.Native.environment access) input =
      (OrderFinding.Native.sourceOutcomePMF access).map
        (fun outcome => decodedValue (.bits outcome)) := by
  let env := Sampling.Native.environment access
  have records := AlgorithmRun.RetainedRecord.executionDistribution_eq_map
    (key := resultKey t width) (shape := .unsignedWord t) (fresh := resultFresh t width)
    (sampleRun t width) (run t width) env (decodeRecord t width)
    (runtimeExact_execute_eq_map t width env) input
  have decoded :
      (run t width).outputDistribution env input =
        ((sampleRun t width).outputDistribution env input).map decodedValue := by
    change ((run t width).executionDistribution env input).map (run t width).result =
      (((sampleRun t width).executionDistribution env input).map
        (sampleRun t width).result).map decodedValue
    rw [records, PMF.map_comp, PMF.map_comp]
    congr 1
    funext record
    exact runtimeExact_decoded_result t width record
  rw [decoded, show (sampleRun t width).outputDistribution env input = _ from
    Sampling.Native.Framed.outputDistribution_eq (pre width) (pre_quantumWires width) access input,
    PMF.map_comp]
  rfl

/-- The canonical interpretation and original represented inputs yield an exact-grid word. -/
lemma runtimeExact_successProbability_eq_one {N x r t width : Nat}
    (access : ModExpOracleAccess N x t width) (hinput : OrderFinding.Input N x r)
    (_positive : 0 < t) (dyadic : r ∣ 2 ^ t)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    (canonical : environment.quantum = OrderFinding.Native.interpretation access)
    {Reference : Register}
    (input : OracleInput (Sampling.Native.Framed.model t width).classicalOracles
      (pre width) Reference)
    (_represented : HasSourceInputs hinput access input.caller.localState) :
    ((run t width).outputDistribution environment input).toOuterMeasure
      {word | SuccessfulOutcome r word} = 1 := by
  have same := Sampling.Native.environment_eq_of_quantum access environment canonical
  subst environment
  rw [runtimeExact_outputDistribution_eq, PMF.toOuterMeasure_map_apply]
  change (OrderFinding.Native.sourceOutcomePMF access).toOuterMeasure
    {outcome | OrderFinding.Native.ExactOutcome r t outcome} = 1
  exact OrderFinding.Native.exactMeasurementModel hinput access dyadic

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint.Runtime
