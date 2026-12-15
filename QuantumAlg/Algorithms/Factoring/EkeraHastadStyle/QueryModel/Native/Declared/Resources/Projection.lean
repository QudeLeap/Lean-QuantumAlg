/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Readouts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Quantum.Time
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources
import all QuantumAlg.Core.Execution.Time

/-! # Original quantum budgets projected from the exact paid one-shot body -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (parameter : CInputRef base (ParameterShape N))

/-- Original nonclassical multiplicities still hold for every actual measured body path. -/
lemma declaredSample_body_quantumCount (event : Resource.Event (model N))
    (nonClassical : ∀ coordinate, event ≠ .classicalOperation coordinate)
    (path : (body base noQuantum N parameter).Path) :
    ResourcePool.count event ((body base noQuantum N parameter).resourcePool path) =
      ResourcePool.count event (memberEventBudget N) := by
  change ResourcePool.count event ((selected base noQuantum N parameter).resourcePool path.1 +
    (ResourcePool.ofList ((Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).eventTrace path.2.1) +
        ResourcePool.singleton (model := model N)
          (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N)))))) = _
  rw [ResourcePool.count_add, selected_quantumCount base noQuantum N parameter event nonClassical,
    readouts_events, ResourcePool.ofList_replicate]
  exact (ResourcePool.count_add event (StoredOperands.originalUnitaryEvents N) _).symm

/-- The additional native classical operations consume no time in the original quantum metric. -/
lemma declaredSelected_quantumTime :
    ∀ path : (selected base noQuantum N parameter).Path,
      (selected base noQuantum N parameter).quantumTime path =
        StoredOperands.stageQuantumTime N := by
  refine StoredOperands.selectedCases base noQuantum N parameter
    (fun code => ∀ path : code.Path, code.quantumTime path = StoredOperands.stageQuantumTime N)
    ?_ ?_
  · exact fun _ path => StoredOperands.normalizedStage_quantumTime _ _ path
  · intro _ _path
    change DepthExpr.depthEval Resource.Event.quantumDuration
      ((Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
        (Native.zeroParameter N)).eventDepth BitWord.model .empty) = _
    rw [Native.declaredMember, unitaryOfEqualWires_depth]
    unfold ShortDLP.DeclaredStage.circuit StoredOperands.stageQuantumTime
    change DepthExpr.depthEval Resource.Event.quantumDuration
      ((StoredOperands.canonicalPrep N).eventDepth BitWord.model .empty) +
        (1 + DepthExpr.depthEval Resource.Event.quantumDuration
          ((StoredOperands.canonicalReadout N).eventDepth BitWord.model .empty)) = _
    rw [Nat.add_assoc]

/-- Original stage time is preserved through the zero-duration Z and pack operations. -/
lemma declaredSample_body_quantumTime (path : (body base noQuantum N parameter).Path) :
    (body base noQuantum N parameter).quantumTime path = StoredOperands.stageQuantumTime N := by
  change (selected base noQuantum N parameter).quantumTime path.1 +
    ((Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model)
      (readouts base noQuantum N)).depth Resource.Event.quantumDuration path.2.1 + 0) = _
  rw [declaredSelected_quantumTime, readouts_depth]
  simp only [Resource.Event.quantumDuration_measurement, Nat.mul_zero, Nat.add_zero]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
