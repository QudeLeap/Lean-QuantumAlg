/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage.Macros

/-! # Original native gate counts for one declared member and one physical bank reset -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

noncomputable section

private lemma member_toffoli_zero (N : Nat) :
    ResourcePool.count (model := model N) (.gate AlgorithmGate.Coordinate.toffoli)
      (memberEventBudget N) = 0 := by
  have prepared := UnitaryCircuit.unitaryCircuit_event_count_classical_context
    (ShortDLP.DeclaredStage.prepare N (Native.parameters N))
    BitWord.model .empty (.gate AlgorithmGate.Coordinate.toffoli)
  have readout := UnitaryCircuit.unitaryCircuit_event_count_classical_context
    (ShortDLP.DeclaredStage.readout N (Native.parameters N))
    BitWord.model .empty (.gate AlgorithmGate.Coordinate.toffoli)
  rw [memberEventBudget]
  simp only [ResourcePool.count_add]
  rw [prepared, readout]
  simp only [ShortDLP.DeclaredStage.prepare,
    UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventCost,
    ShortDLP.DeclaredStage.declaredStage_readout_nativeCount]
  have hadamardCost := congrArg
    (ResourcePool.count (model := .quantum AlgorithmGate.model
      (ShortDLP.declaredModel N (Native.parameters N)))
      (.gate .toffoli))
    (Gate.HadamardLayer.hadamardLayer_circuit_eventCost
      (ShortDLP.declaredModel N (Native.parameters N))
      (ShortDLP.firstBits (Native.parameters N) + (Native.parameters N).ell))
  rw [hadamardCost]
  simp

lemma member_singleQubit_count (N : Nat) :
    ResourcePool.count (model := model N) (.gate AlgorithmGate.Coordinate.singleQubit)
      (memberEventBudget N) =
        ShortDLP.DeclaredStage.sourceMacroCount N (Native.parameters N) "hadamard" +
          3 * ShortDLP.DeclaredStage.sourceMacroCount
            N (Native.parameters N) "controlled-phase" := by
  have word := UnitaryCircuit.unitaryCircuit_event_count_classical_context
    (ShortDLP.DeclaredStage.circuit N (Native.parameters N) 1 1)
    BitWord.model .empty (.gate AlgorithmGate.Coordinate.singleQubit)
  have exactWord := word.trans
    (ShortDLP.DeclaredStage.declaredStage_singleQubit_eq_sourceMacros
      N (Native.parameters N) 1 1)
  change ResourcePool.count (model := model N) (.gate .singleQubit)
    ((ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventCost BitWord.model .empty +
      (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
        (ShortDLP.DeclaredStage.readout N (Native.parameters N)).eventCost
          BitWord.model .empty)) = _ at exactWord
  simp only [memberEventBudget, ResourcePool.count_add]
  simpa using exactWord

lemma member_cnot_count (N : Nat) :
    ResourcePool.count (model := model N) (.gate AlgorithmGate.Coordinate.cnot)
      (memberEventBudget N) =
        2 * ShortDLP.DeclaredStage.sourceMacroCount
          N (Native.parameters N) "controlled-phase" +
        3 * ShortDLP.DeclaredStage.sourceMacroCount N (Native.parameters N) "swap" := by
  have word := UnitaryCircuit.unitaryCircuit_event_count_classical_context
    (ShortDLP.DeclaredStage.circuit N (Native.parameters N) 1 1)
    BitWord.model .empty (.gate AlgorithmGate.Coordinate.cnot)
  have exactWord := word.trans
    (ShortDLP.DeclaredStage.declaredStage_cnot_eq_sourceMacros
      N (Native.parameters N) 1 1)
  change ResourcePool.count (model := model N) (.gate .cnot)
    ((ShortDLP.DeclaredStage.prepare N (Native.parameters N)).eventCost BitWord.model .empty +
      (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
        (ShortDLP.DeclaredStage.readout N (Native.parameters N)).eventCost
          BitWord.model .empty)) = _ at exactWord
  simp only [memberEventBudget, ResourcePool.count_add]
  simpa using exactWord

private lemma reset_gate_count (N : Nat)
    (coordinate : AlgorithmGate.Coordinate) :
    ResourcePool.count (model := model N) (.gate coordinate) (resetEventBudget N) =
      ShortDLP.totalQubits (Native.parameters N) *
        (if coordinate = .singleQubit then 1 else 0) := by
  cases coordinate <;>
    simp [resetEventBudget, ZReset.Bank.envelope, ZReset.eventEnvelope, eq_comm]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
