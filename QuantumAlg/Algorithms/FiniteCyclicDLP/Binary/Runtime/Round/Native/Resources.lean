/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.NativeAccounting
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Round
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents
import all QuantumAlg.Primitives.QFT.Native.Inverse.Depth
import all QuantumAlg.Primitives.QFT.Native.Inverse.Resources
import all QuantumAlg.Core.Base.UnitaryCircuit.Tensor
import all QuantumAlg.Core.Base.Depth.Transform

/-! # The actual query and inverse Fourier pair retain the original resources -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution

noncomputable section

/-- The binary query on the complete caller bank is still one granted query. -/
lemma oracleWord_eventTrace (geometry : Geometry) (operations : ClassicalOpModel)
    (services : ClassicalOracleModel) :
    (oracleWord geometry).eventTrace operations services = [.oracle .ux] :=
  rfl

/-- Both actual Fourier transforms contribute exactly their original native counts. -/
lemma inverseFourierWord_event_count (geometry : Geometry)
    (event : Resource.Event (.quantum AlgorithmGate.model geometry.oracleModel)) :
    let t := geometry.phaseWidth
    ResourcePool.count (AlgorithmGate.Ratio.includeEvent (numeratorWidth := 1)
      (denominatorWidth := geometry.orderWidth + 1) event)
      (inverseFourierWord geometry).eventCost =
      2 * ((t + 3 * t.choose 2) * (if .gate .singleQubit = event then 1 else 0) +
        (2 * t.choose 2 + 3 * (t / 2)) * (if .gate .cnot = event then 1 else 0)) := by
  dsimp only
  rw [inverseFourierWord, AlgorithmGate.Ratio.includeWord_event_count]
  let word := QuantumFourierTransform.Native.inverseCircuit geometry.oracleModel
    geometry.phaseWidth
  let spectator := UnitaryCircuit.identity AlgorithmGate.model geometry.oracleModel
    geometry.workspaceLayout
  change ResourcePool.count event
    (UnitaryCircuit.tensor (ConcreteCircuitAccess.pairConsecutiveCircuit word)
      spectator geometry.layout_disjoint).eventCost = _
  rw [UnitaryCircuit.tensor_native_eventCost]
  rw [show spectator.eventCost = 0 from UnitaryCircuit.identity_eventCost]
  rw [add_zero, ConcreteCircuitAccess.pairConsecutiveCircuit_eventCost, ResourcePool.count_add]
  have count := QuantumFourierTransform.Native.qftNative_inverseCircuit_event_count
    geometry.oracleModel event geometry.phaseWidth
  exact (congrArg₂ Nat.add count count).trans (two_mul _).symm

/-- The two inverse transforms execute in the original parallel layer. -/
lemma inverseFourierWord_unitDepth (geometry : Geometry) :
    let t := geometry.phaseWidth
    (inverseFourierWord geometry).evaluatedEventDepth (fun _ => 1) =
      t + 5 * t.choose 2 + (if t / 2 = 0 then 0 else 3) := by
  dsimp only
  change DepthExpr.depthEval (fun _ => 1) (inverseFourierWord geometry).eventDepth = _
  rw [inverseFourierWord, AlgorithmGate.Ratio.includeWord_eventDepth,
    DepthExpr.depthEval_mapSchedule]
  let word := QuantumFourierTransform.Native.inverseCircuit geometry.oracleModel
    geometry.phaseWidth
  let spectator := UnitaryCircuit.identity AlgorithmGate.model geometry.oracleModel
    geometry.workspaceLayout
  change (UnitaryCircuit.tensor (ConcreteCircuitAccess.pairConsecutiveCircuit word)
      spectator geometry.layout_disjoint).evaluatedEventDepth (fun _ => 1) = _
  rw [UnitaryCircuit.tensor_native_evaluatedEventDepth]
  rw [show spectator.evaluatedEventDepth (fun _ => 1) = 0 from
    UnitaryCircuit.evaluatedEventDepth_identity _, Nat.max_zero,
    ConcreteCircuitAccess.pairConsecutiveCircuit_evaluatedEventDepth]
  exact QuantumFourierTransform.Native.qftNative_inverseCircuit_unit_depth
    geometry.oracleModel geometry.phaseWidth

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
