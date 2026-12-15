/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round.Reset.Resources
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # The full actual round retains the original query, Fourier, readout, and reset time -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (prepare : Circuit (geometry.model G) ctx ctx)
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (qubits : ∀ wire : Fin ctx.systemCount, (ctx.quantumLayout.wire wire).dimension = 2)
    (readouts : List (ZReadout ctx)) (scratch : CWriteRef ctx (.finite 2))

private def queryCode : Circuit (geometry.model G) ctx ctx :=
  .unitary (unitaryOfEqualWires geometry.layout ctx.quantumLayout same (oracleWord geometry))

private def fourierCode : Circuit (geometry.model G) ctx ctx :=
  .unitary (unitaryOfEqualWires geometry.layout ctx.quantumLayout same
    (inverseFourierWord geometry))

private def observeCode : Circuit (geometry.model G) ctx ctx :=
  Circuit.measurementSequence readouts

private def clearCode : Circuit (geometry.model G) ctx ctx :=
  ZReset.sequence (resetRealizations geometry qubits) (ZReset.Bank.readouts qubits scratch)
    BitWord.model (ClassicalFiniteGroupOracle.model G)

private def fourierTimeLimit (phaseWidth : Nat) : Nat :=
  phaseWidth + 5 * phaseWidth.choose 2 + if phaseWidth / 2 = 0 then 0 else 3

private lemma roundFourier_time :
    (fourierCode (G := G) same).quantumTime () ≤ fourierTimeLimit geometry.phaseWidth := by
  apply ((fourierCode (G := G) same).quantumTime_le_unitDepth ()).trans
  change DepthExpr.depthEval (fun _ => 1)
    ((unitaryOfEqualWires geometry.layout ctx.quantumLayout same
      (inverseFourierWord geometry)).eventDepth BitWord.model
        (ClassicalFiniteGroupOracle.model G)) ≤ _
  rw [unitaryOfEqualWires_depth, UnitaryCircuit.unitaryCircuit_unit_depth_classical_context]
  exact Nat.le_of_eq (inverseFourierWord_unitDepth geometry)

/-- The actual trailing instructions have the same old independent time allowance.
The preparation contributes its actual selected path time. -/
lemma roundWithPreparation_quantumTime_le
    (path : (roundWithPreparation prepare same qubits readouts scratch).Path) :
    (roundWithPreparation prepare same qubits readouts scratch).quantumTime path ≤
      prepare.quantumTime path.1.1 + 1 + fourierTimeLimit geometry.phaseWidth +
        readouts.length + 2 * ctx.systemCount := by
  let query := queryCode (G := G) same
  let fourier := fourierCode (G := G) same
  let observe := observeCode (G := G) (geometry := geometry) readouts
  let clear := clearCode (G := G) (geometry := geometry) qubits scratch
  let header := prepare.seq query
  let tail := fourier.seq (observe.seq clear)
  let leftPath : header.Path := path.1
  let rightPath : tail.Path := path.2
  have unfoldTime := Circuit.quantumTime_seq header tail leftPath rightPath
  have headerTime : header.quantumTime leftPath = prepare.quantumTime leftPath.1 + 1 :=
    Circuit.quantumTime_seq prepare query leftPath.1 leftPath.2
  have tailTime := Circuit.quantumTime_seq fourier (observe.seq clear)
    rightPath.1 rightPath.2
  have measuredResetTime : (observe.seq clear).quantumTime rightPath.2 =
      observe.quantumTime rightPath.2.1 + clear.quantumTime rightPath.2.2 :=
    Circuit.quantumTime_seq observe clear rightPath.2.1 rightPath.2.2
  have qftBound := roundFourier_time (G := G) same
  have measureBound := (observe.quantumTime_le_unitDepth rightPath.2.1).trans_eq
    (Circuit.measurementSequence_unitDepth readouts rightPath.2.1)
  have resetBound := roundReset_quantumTime_le (G := G) geometry qubits scratch rightPath.2.2
  rw [measuredResetTime] at tailTime
  have after := (unfoldTime.trans (congrArg₂ Nat.add headerTime tailTime)).le
  exact after.trans (by
    calc
      _ ≤ (prepare.quantumTime leftPath.1 + 1) +
          (fourierTimeLimit geometry.phaseWidth + (readouts.length + 2 * ctx.systemCount)) :=
        Nat.add_le_add_left (Nat.add_le_add qftBound (Nat.add_le_add measureBound resetBound)) _
      _ = _ := by simp only [leftPath, Nat.add_assoc])

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
