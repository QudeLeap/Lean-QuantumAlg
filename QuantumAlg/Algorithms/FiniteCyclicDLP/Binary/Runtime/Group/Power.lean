/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Record
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record

/-! # Full execution of the borrowed-input square and multiply service -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {gates : GateModel} {oracles : OracleModel}
    {ctx : RuntimeCtx .quantum}

private abbrev GroupStore (G : Type u) [Group G] [Fintype G] (ctx : RuntimeCtx .quantum) :=
  Store ctx × (ClassicalFiniteGroupOracle.model G).HiddenState

local notation "m" => groupExec (G := G) (gates := gates) (oracles := oracles)

variable (generator : CInputRef ctx (.finite (cardinality G)))
    (result : CWriteRef ctx .bit)

private abbrev multiply :=
  groupOperand (gates := gates) (oracles := oracles) generator Query.multiplyRight result

private abbrev multiplyRecord :=
  groupOperandRecord (gates := gates) (oracles := oracles) generator Query.multiplyRight result

private abbrev idle := Circuit.id (model := m) (allowAllocation := true) ctx

private def groupMultiplyChoice (bit : CInputRef ctx .bit) : Circuit m ctx ctx :=
  .ifBit (model := m) bit (multiply generator result) idle

private def groupMultiplyRecord (bit : CInputRef ctx .bit) (input : GroupStore G ctx) :
    GroupStore G ctx × (groupMultiplyChoice (gates := gates) (oracles := oracles)
      generator result bit).Path :=
  Circuit.conditionalClassicalStep (multiply generator result) idle
    (multiplyRecord generator result) (fun value => (value, ())) (input.1.read bit).toBool input

private lemma groupMultiply_executes (bit : CInputRef ctx .bit) (quantum : oracles.Interpretation)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((ClassicalFiniteGroupOracle.model G).HiddenState × History)) :
    (groupMultiplyChoice (gates := gates) generator result bit).execute
      (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
      state.mapClassical (fun row =>
        let step := groupMultiplyRecord (gates := gates) (oracles := oracles) generator result bit
          (row.1, row.2.1)
        (step.1.1, (step.1.2, (row.2.2, step.2)))) := by
  let environment := oracleEnvironment (G := G) (gates := gates) quantum
  unfold groupMultiplyChoice
  refine (Circuit.execute_ifBit_mapClassical environment bit (multiply generator result) idle
    (multiplyRecord generator result) (fun input => (input, ()))
    (groupOperand_executeRecord generator Query.multiplyRight result quantum) ?_
    Reference state).trans ?_
  · intro Ref H _ input
    unfold idle
    rw [Circuit.execute_id_mapClassical]
    apply ExecutionState.executionState_mapClassical_congr_decision
    intro row
    rfl
  · exact ExecutionState.executionState_mapClassical_congr state rfl

private def groupPowerRecord (bit : CInputRef ctx .bit) (input : GroupStore G ctx) :
    GroupStore G ctx × (groupPowerStep (gates := gates) (oracles := oracles)
      generator bit result).Path :=
  Circuit.sequenceRecord (groupQuery (G := G) .square result)
    (groupMultiplyChoice generator result bit) (groupQueryRecord (G := G) .square result)
    (groupMultiplyRecord generator result bit) input

private lemma groupPower_executes (bit : CInputRef ctx .bit) (quantum : oracles.Interpretation)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((ClassicalFiniteGroupOracle.model G).HiddenState × History)) :
    (groupPowerStep (gates := gates) generator bit result).execute
      (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
      state.mapClassical (fun row =>
        let step := groupPowerRecord (gates := gates) (oracles := oracles) generator result bit
          (row.1, row.2.1)
        (step.1.1, (step.1.2, (row.2.2, step.2)))) := by
  exact Circuit.execute_sequenceRecord (groupQuery (G := G) .square result)
    (groupMultiplyChoice generator result bit) (oracleEnvironment (G := G) (gates := gates) quantum)
    (groupQueryRecord (G := G) .square result) (groupMultiplyRecord generator result bit)
    (groupQuery_executeRecord (G := G) quantum .square result)
    (groupMultiply_executes generator result bit quantum) Reference state

variable {width : Nat}
    (candidate : CInputRef ctx (.unsignedWord width))
    (target : CInputRef ctx (.finite (cardinality G)))

private def groupScan :
    Circuit (groupExec (G := G) (gates := gates) (oracles := oracles)) ctx ctx :=
  Circuit.forRange width (fun index => groupPowerStep generator (.wordBitGet candidate index)
    result)

private def groupScanRecord :
    GroupStore G ctx → GroupStore G ctx ×
      (groupScan (gates := gates) (oracles := oracles) generator result candidate).Path :=
  Circuit.forRangeRecord width
    (fun index => groupPowerStep generator (.wordBitGet candidate index) result)
    (fun index => groupPowerRecord generator result (.wordBitGet candidate index))

private def groupSuffix : Circuit (groupExec (G := G) (gates := gates) (oracles := oracles))
    ctx ctx :=
  (groupScan generator result candidate).seq (groupOperand target Query.equals result)

private def groupSuffixRecord :
    GroupStore G ctx → GroupStore G ctx ×
      (groupSuffix (gates := gates) (oracles := oracles) generator result candidate target).Path :=
  Circuit.sequenceRecord (groupScan generator result candidate)
    (groupOperand target Query.equals result) (groupScanRecord generator result candidate)
    (groupOperandRecord (gates := gates) (oracles := oracles) target Query.equals result)

/-- The same actual program records the reset, whole exponent scan, and target result. -/
def groupCheckRecord :
    GroupStore G ctx → GroupStore G ctx ×
      (groupCheck (gates := gates) (oracles := oracles) generator target candidate result).Path :=
  Circuit.sequenceRecord (groupQuery (G := G) .reset result)
    (groupSuffix generator result candidate target)
    (groupQueryRecord (G := G) .reset result) (groupSuffixRecord generator result candidate target)

/-- The complete native witness keeps the actual finite service and arbitrary reference data. -/
lemma groupCheck_executes (quantum : oracles.Interpretation)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference ((ClassicalFiniteGroupOracle.model G).HiddenState × History)) :
    (groupCheck (gates := gates) generator target candidate result).execute
      (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
      state.mapClassical (fun row =>
        let step := groupCheckRecord (gates := gates) (oracles := oracles)
          generator result candidate target (row.1, row.2.1)
        (step.1.1, (step.1.2, (row.2.2, step.2)))) := by
  let environment := oracleEnvironment (G := G) (gates := gates) quantum
  have scan := Circuit.execute_forRangeRecord width
    (fun index => groupPowerStep generator (.wordBitGet candidate index) result) environment
    (fun index => groupPowerRecord generator result (.wordBitGet candidate index))
    (fun index => groupPower_executes generator result (.wordBitGet candidate index) quantum)
  have suffix := Circuit.execute_sequenceRecord (groupScan generator result candidate)
    (groupOperand target Query.equals result) environment (groupScanRecord generator result
      candidate) (groupOperandRecord (gates := gates) (oracles := oracles) target Query.equals
      result)
    scan (groupOperand_executeRecord target Query.equals result quantum)
  exact Circuit.execute_sequenceRecord (groupQuery (G := G) .reset result)
    (groupSuffix generator result candidate target) environment
    (groupQueryRecord (G := G) .reset result) (groupSuffixRecord generator result candidate target)
    (groupQuery_executeRecord (G := G) quantum .reset result) suffix Reference state

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
