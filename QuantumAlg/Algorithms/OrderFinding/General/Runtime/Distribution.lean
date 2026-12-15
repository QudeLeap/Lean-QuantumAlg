/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Execution
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Support
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Framed.Distribution
import all QuantumAlg.Core.Execution.Retained.Distribution

/-!
# Output distribution of the actual width-only runtime program

The very same sample record, its actual input reads and its measured phase
word determine the recovered result. The full record law retains the real
paths; its output marginal is the unchanged native Born law followed by the
original pure recovery function. No old specialized run replaces this code.
-/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The original mathematical recovery function, used only to state the result law. -/
def recoveredValue {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width) :
    CShape.Value (.bits t) → CShape.Value (outputShape t)
  | .bits bits => ClassicalRoutines.OrderRecovery.Native.encodeOutput
      (ClassicalAlgorithms.OrderRecovery.recoverUnitOrder
        (recoverySpec hinput access) (semanticInput hinput access bits))

/-- The actual runtime recovery consumes its own source inputs and measured phase word. -/
lemma recoveryStep_output {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    (store : Store (samplingPost t width))
    (modulusValue : store.read (samplingInput t width (modulusSourceRef width)) =
      .unsignedWord (modulusSpec hinput access).extendedWord)
    (baseValue : store.read (samplingInput t width (baseSourceRef width)) =
      encodedBase hinput access) :
    (recoveryStep t width store).1.read (.storage (resultRef t width).toCStorageRef) =
      recoveredValue hinput access (store.read (sampleRef t width)) := by
  cases measured : store.read (sampleRef t width) with
  | bits bits =>
      exact recoveryStep_output_of_bits hinput access store bits modulusValue baseValue measured

/-- The complete record distribution maps the same actual source records and real paths. -/
lemma executionDistribution_eq_map (t width : Nat)
    (environment : (Sampling.Native.Framed.model t width).Environment)
    {Reference : Register}
    (input : Execution.OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference) :
    (run t width).executionDistribution environment input =
      ((samplingRun t width).executionDistribution environment input).map
        (recoveredRecord t width) := by
  exact AlgorithmRun.RetainedRecord.executionDistribution_eq_map
    (key := resultKey t width) (shape := outputShape t) (fresh := resultFresh t width)
    (samplingRun t width) (run t width) environment (recoveredRecord t width)
    (fun Reference state => execute_eq_map t width environment Reference state) input

/-- Each supported actual source record returns recovery of its own measured bits. -/
lemma recoveredRecord_result {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    {Reference : Register}
    (input : Execution.OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference)
    (valid : HasSourceInputs hinput access input.caller.localState)
    (record : (samplingRun t width).Record)
    (supported : record ∈ ((samplingRun t width).executionDistribution
      (Sampling.Native.environment access) input).support) :
    (run t width).result (recoveredRecord t width record) =
      recoveredValue hinput access ((samplingRun t width).result record) := by
  have reads := supported_source_reads hinput access input valid record supported
  exact recoveryStep_output hinput access record.1 reads.1 reads.2

/-- The full output marginal follows actual sampling by actual runtime recovery. -/
lemma outputDistribution_eq_recovery {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    {Reference : Register}
    (input : Execution.OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference)
    (valid : HasSourceInputs hinput access input.caller.localState) :
    (run t width).outputDistribution (Sampling.Native.environment access) input =
      ((samplingRun t width).outputDistribution (Sampling.Native.environment access) input).map
        (recoveredValue hinput access) := by
  change ((run t width).executionDistribution (Sampling.Native.environment access) input).map
      (run t width).result =
    (((samplingRun t width).executionDistribution (Sampling.Native.environment access)
      input).map (samplingRun t width).result).map (recoveredValue hinput access)
  rw [executionDistribution_eq_map, PMF.map_comp, PMF.map_comp]
  apply PMF.ext
  intro output
  rw [PMF.map_apply, PMF.map_apply]
  apply tsum_congr
  intro record
  by_cases supported : record ∈ ((samplingRun t width).executionDistribution
      (Sampling.Native.environment access) input).support
  · rw [Function.comp_apply, Function.comp_apply,
      recoveredRecord_result hinput access input valid record supported]
  · have absent := (PMF.apply_eq_zero_iff _ record).2 supported
    simp only [absent, ite_self]

/-- The actual new program has the original native Born law followed by unchanged recovery. -/
lemma outputDistribution_eq {N x r t width : Nat}
    (hinput : OrderFinding.Input N x r) (access : ModExpOracleAccess N x t width)
    {Reference : Register}
    (input : Execution.OracleInput
      (Sampling.Native.Framed.model t width).classicalOracles (pre width) Reference)
    (valid : HasSourceInputs hinput access input.caller.localState) :
    (run t width).outputDistribution (Sampling.Native.environment access) input =
      (OrderFinding.Native.sourceOutcomePMF access).map
        (fun outcome => recoveredValue hinput access (.bits outcome)) := by
  rw [outputDistribution_eq_recovery hinput access input valid]
  rw [show (samplingRun t width).outputDistribution (Sampling.Native.environment access) input =
    (OrderFinding.Native.sourceOutcomePMF access).map CShape.Value.bits from
      Sampling.Native.Framed.outputDistribution_eq
        (pre width) (pre_quantumWires width) access input]
  rw [PMF.map_comp]
  rfl

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceRuntimeEndpoint
