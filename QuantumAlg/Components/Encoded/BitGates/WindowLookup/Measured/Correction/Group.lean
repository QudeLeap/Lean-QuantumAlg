/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ExecutionState.Map
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Selected.Conditional
import all QuantumAlg.Core.Execution.Time

/-!
# One fixed parallel correction selected by a shared measurement cell

The caller has already placed the correction on the complete group of
physical wires. One existing finite read selects the complete native arm
or the identity on the same live registers.
-/

namespace QuantumAlg.EncodedBit.WindowLookup

open Execution

noncomputable section

variable {ctx : RuntimeCtx .quantum} {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {services : ClassicalOracleModel}

private abbrev GroupCode :=
  Circuit (.quantum gates oracles operations services) ctx ctx false

private def groupIdle : UnitaryCircuit gates oracles ctx.quantumLayout :=
  .identity gates oracles ctx.quantumLayout

/-- Select a fixed native group instruction by its original finite-two output. -/
def resultCellGroupCorrection (input : CInputRef ctx (.finite 2))
    (correction : UnitaryCircuit gates oracles ctx.quantumLayout) :
    GroupCode (ctx := ctx) (gates := gates) (oracles := oracles)
      (operations := operations) (services := services) :=
  .ifOutcome input 1 (.unitary correction) (.unitary (groupIdle (ctx := ctx)))

/-- The actual branch records the original Store and the selected complete arm. -/
def resultCellGroupRecord (input : CInputRef ctx (.finite 2))
    (correction : UnitaryCircuit gates oracles ctx.quantumLayout) (store : Store ctx) :
    Store ctx ×
      (resultCellGroupCorrection (operations := operations) (services := services)
        input correction).Path := by
  change Store ctx × (Unit ⊕ Unit)
  exact (store, if decide ((store.read input).toFin = 1) then .inl () else .inr ())

/-- The full reference sees exactly the fixed group arm selected by the actual cell. -/
lemma resultCellGroupCorrection_execute (input : CInputRef ctx (.finite 2))
    (correction : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (resultCellGroupCorrection input correction)
      (resultCellGroupRecord input correction)
      (fun store => (if decide ((store.read input).toFin = 1) then correction
        else groupIdle).matrix environment.quantum) environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord
  refine (Circuit.ifOutcomeUnitary_execute (allowAllocation := false) input 1 correction
    groupIdle environment state).trans ?_
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _

/-- Each group is bounded in parallel by the scheduled depth of its fixed native arm. -/
lemma resultCellGroupCorrection_quantumTime_le (input : CInputRef ctx (.finite 2))
    (correction : UnitaryCircuit gates oracles ctx.quantumLayout) (bound : Nat)
    (within : correction.evaluatedEventDepth (fun _ => 1) ≤ bound)
    (path : (resultCellGroupCorrection (operations := operations) (services := services)
      input correction).Path) :
    (resultCellGroupCorrection input correction).quantumTime path ≤ bound := by
  apply (Circuit.quantumTime_le_unitDepth _ path).trans
  change Unit ⊕ Unit at path
  cases path with
  | inl _ =>
      change DepthExpr.depthEval (fun _ => 1)
        (correction.eventDepth operations services) ≤ bound
      rwa [UnitaryCircuit.unitaryCircuit_unit_depth_classical_context]
  | inr _ =>
      change 0 ≤ bound
      exact Nat.zero_le bound

end

end QuantumAlg.EncodedBit.WindowLookup
