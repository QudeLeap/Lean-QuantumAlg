/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Native.Resources
import all QuantumAlg.Primitives.ZReset.Sequence
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # The round's actual physical reset retains its old gate and time allowances -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] (geometry : Geometry) {ctx : RuntimeCtx .quantum}
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (scratch : CWriteRef ctx (.finite 2))

local notation "resetModel" => geometry.model G
local notation "resetters" => resetRealizations geometry qubits
local notation "readouts" => ZReset.Bank.readouts qubits scratch
local notation "resetCode" => ZReset.sequence (allowAllocation := true) resetters readouts
  BitWord.model (ClassicalFiniteGroupOracle.model G)
local notation "oneX" => ResourcePool.singleton (model := resetModel)
  (Resource.Event.gate AlgorithmGate.Coordinate.singleQubit)

private lemma resetCorrection_events (wire : Fin ctx.systemCount)
    (amount : Fin (ctx.quantumLayout.wire wire).dimension) :
    ((resetters wire amount).circuit.eventTrace BitWord.model
      (ClassicalFiniteGroupOracle.model G)) =
      (if amount = 0 then [] else [.gate .singleQubit]) := by
  change (AlgorithmGate.Ratio.includeWord (numeratorWidth := 1)
    (denominatorWidth := geometry.orderWidth + 1)
      (QuditShift.qubitShiftCircuit ctx.quantumLayout wire (qubits wire)
        geometry.oracleModel amount)).eventTrace BitWord.model
        (ClassicalFiniteGroupOracle.model G) = _
  rw [AlgorithmGate.Ratio.includeWord_eventTrace,
    QuditShift.qubitShiftCircuit_events ctx.quantumLayout wire (qubits wire)
      geometry.oracleModel amount BitWord.model (ClassicalFiniteGroupOracle.model G)]
  split <;> rfl

/-- The actual reset uses one measurement and at most one X per original wire. -/
lemma roundReset_pool_le (path : (resetCode).Path) :
    (resetCode).resourcePool path ≤ ctx.systemCount • ZReset.eventEnvelope 2 (oneX) := by
  refine (ZReset.zReset_sequence_resourcePool_le (allowAllocation := true)
    resetters readouts (fun _ => oneX) ?_ path).trans_eq ?_
  · intro item amount
    rw [resetCorrection_events (G := G) geometry qubits]
    split <;> simp [ResourcePool.ofList, ResourcePool.singleton]
  · unfold ZReset.sequenceEnvelope ZReset.Bank.readouts
    rw [List.map_ofFn]
    change (List.ofFn (fun wire : Fin ctx.systemCount =>
      ZReset.eventEnvelope (ctx.quantumLayout.wire wire).dimension (oneX))).sum = _
    simp only [qubits, List.ofFn_const, List.sum_replicate]

private lemma resetCorrection_unitDepth_le (wire : Fin ctx.systemCount)
    (amount : Fin (ctx.quantumLayout.wire wire).dimension) :
    DepthExpr.depthEval (fun _ => 1) ((resetters wire amount).circuit.eventDepth
      BitWord.model (ClassicalFiniteGroupOracle.model G)) ≤ 1 := by
  change DepthExpr.depthEval (fun _ => 1)
    ((AlgorithmGate.Ratio.includeWord (numeratorWidth := 1)
      (denominatorWidth := geometry.orderWidth + 1)
      (QuditShift.qubitShiftCircuit ctx.quantumLayout wire (qubits wire)
        geometry.oracleModel amount)).eventDepth BitWord.model
        (ClassicalFiniteGroupOracle.model G)) ≤ _
  rw [AlgorithmGate.Ratio.includeWord_eventDepth, DepthExpr.depthEval_mapSchedule]
  simp only [Bool.false_eq_true, ↓reduceIte, Function.comp_def,
    UnitaryCircuit.unitaryCircuit_unit_depth_classical_context]
  by_cases zero : amount = 0
  · simp only [QuditShift.qubitShiftCircuit, ite_eq_left zero]
    exact Nat.zero_le 1
  · simp only [QuditShift.qubitShiftCircuit, ite_eq_right zero]
    exact Nat.le_refl 1

/-- All real reset paths retain the old conservative two layers per physical qubit. -/
lemma roundReset_quantumTime_le (path : (resetCode).Path) :
    (resetCode).quantumTime path ≤ 2 * ctx.systemCount := by
  apply ((resetCode).quantumTime_le_unitDepth path).trans
  refine (ZReset.zReset_sequence_depth_le (allowAllocation := true) resetters readouts
    (fun _ => 1) (fun _ => 1) (fun item => resetCorrection_unitDepth_le (G := G) geometry
      qubits item.wire) path).trans_eq ?_
  unfold ZReset.sequenceDepthEnvelope
  change ((readouts).map (fun _ => (2 : Nat))).sum = _
  unfold ZReset.Bank.readouts
  rw [List.map_ofFn]
  change (List.ofFn (fun _ : Fin ctx.systemCount => (2 : Nat))).sum = _
  rw [List.ofFn_const, List.sum_replicate, Nat.nsmul_eq_mul, Nat.mul_comm]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
