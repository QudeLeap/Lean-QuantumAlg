/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group
import all QuantumAlg.Core.Execution.Classical.Step.Deterministic
import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv
import all QuantumAlg.Core.Execution.Circuit.Switch

/-! # The native finite selector invokes the original group transition on the actual label -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalFiniteGroupOracle

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

universe u

variable {G : Type u} [Group G] [Fintype G] {gates : GateModel} {oracles : OracleModel}
    {ctx : RuntimeCtx .quantum}

private abbrev service := ClassicalFiniteGroupOracle.model G

private abbrev groupExec := ExecutionModel.quantum gates oracles BitWord.model (service (G := G))

private abbrev Hidden := (service (G := G)).HiddenState

private abbrev oracleEnvironment (quantum : oracles.Interpretation) :
    (groupExec (G := G) (gates := gates) (oracles := oracles)).Environment :=
  ⟨quantum, ClassicalFiniteGroupOracle.interpretation G⟩

private def nextGroup (query : Query (cardinality G)) (hidden : Hidden (G := G)) :
    Hidden (G := G) × CShape.Value .bit :=
  match query with
  | .reset => (encode G 1, .bit false)
  | .square => (encode G (decode G hidden * decode G hidden), .bit false)
  | .multiplyRight right => (encode G (decode G hidden * decode G right), .bit false)
  | .equals right => (hidden, .bit (equalResult G hidden right))

private lemma nextGroup_transition (query : Query (cardinality G)) (hidden : Hidden (G := G))
    (input : ((service (G := G)).inputShape query).Value) :
    (service (G := G)).transition (ClassicalFiniteGroupOracle.interpretation G)
      query hidden input = PMF.pure (nextGroup query hidden) := by
  cases query <;> rfl

private def groupQueryRecord (query : Query (cardinality G)) (result : CWriteRef ctx .bit)
    (entry : Store ctx × Hidden (G := G)) :
    (Store ctx × Hidden (G := G)) ×
      (groupQuery (gates := gates) (oracles := oracles) query result).Path :=
  let returned := nextGroup query entry.2
  ((entry.1.write result returned.2, returned.1), returned.2)

/-- Every actual token updates the service and Store by the original deterministic transition. -/
lemma groupQuery_executeRecord (quantum : oracles.Interpretation)
    (query : Query (cardinality G)) (result : CWriteRef ctx .bit)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (Hidden (G := G) × History)) :
    (groupQuery (gates := gates) (oracles := oracles) query result).execute
      (oracleEnvironment (G := G) (gates := gates) quantum) Reference state =
    state.mapClassical (fun entry =>
      let recorded := groupQueryRecord (gates := gates) (oracles := oracles) query result
        (entry.1, entry.2.1)
      (recorded.1.1, (recorded.1.2, (entry.2.2, recorded.2)))) := by
  unfold groupQuery
  rw [Circuit.execute_classicalQuery]
  refine (queryStep_of_pure _ (ClassicalFiniteGroupOracle.interpretation G)
    (fun hidden _ => nextGroup query hidden) (nextGroup_transition query) state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

variable (operand : CInputRef ctx (.finite (cardinality G)))
    (operation : Fin (cardinality G) → Query (cardinality G)) (result : CWriteRef ctx .bit)

private abbrev groupArm (label : Fin (cardinality G)) : Circuit
    (groupExec (G := G) (gates := gates) (oracles := oracles)) ctx ctx :=
  groupQuery (operation label) result

private abbrev operandPath : (groupOperand (gates := gates) (oracles := oracles)
      operand operation result).Path ≃
    ((label : Fin (cardinality G)) × (groupArm (gates := gates) (oracles := oracles)
      operation result label).Path) := by
  exact Circuit.switchPathEquiv
    (model := groupExec (G := G) (gates := gates) (oracles := oracles))
    (allowAllocation := true) operand (groupArm operation result)

/-- On each supported original input fiber the chosen group quantum context runs one token. -/
lemma groupOperand_decoded_record (quantum : oracles.Interpretation)
    (Reference : Register) (label : Fin (cardinality G)) {History : Type} [Fintype History]
    (state : State ctx Reference (Hidden (G := G) × History))
    (fixed : ∀ entry, 0 < (state.block entry).mass → (entry.1.read operand).toFin = label) :
    let environment := oracleEnvironment (G := G) (gates := gates) quantum
    let decode := operandPath (gates := gates) (oracles := oracles) operand operation result
    @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
      ((groupOperand (gates := gates) (oracles := oracles) operand operation result).execute
        environment Reference state)
      (fun entry => (entry.1, (entry.2.1, (entry.2.2.1, decode entry.2.2.2)))) =
    @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _) state (fun entry =>
      let selected := groupQueryRecord (gates := gates) (oracles := oracles) (operation label)
        result (entry.1, entry.2.1)
      (selected.1.1, (selected.1.2, (entry.2.2, ⟨label, selected.2⟩)))) := by
  let environment := oracleEnvironment (G := G) (gates := gates) quantum
  let arms := groupArm (gates := gates) (oracles := oracles) operation result
  have actual := Circuit.switch_execute_fixed_selector
    (model := groupExec (G := G) (gates := gates) (oracles := oracles))
    (allowAllocation := true) operand arms environment Reference label state fixed
  have recorded := groupQuery_executeRecord (gates := gates) quantum (operation label) result
    Reference state
  change (groupQuery (gates := gates) (oracles := oracles) (operation label) result).execute
    environment Reference state = _ at recorded
  dsimp only
  unfold groupOperand
  refine actual.trans ?_
  change @ExecutionState.mapClassical _ _ _ _ _ (Classical.decEq _)
    ((groupQuery (gates := gates) (oracles := oracles) (operation label) result).execute
      environment Reference state) _ = _
  rw [recorded, ExecutionState.executionState_mapClassical_comp_instances
    (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
