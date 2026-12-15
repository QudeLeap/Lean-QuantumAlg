/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Record
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary.Placement

/-! # The actual embedded open rotation occupies the old physical target and control -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

noncomputable section

open Execution

private lemma operatorAt_congr_ports {m n : Nat} (small : QuantumLayout m) (large : QuantumLayout n)
    {first second : Fin m ↪ Fin n} (same : first = second)
    (firstDim : ∀ i, (small.wire i).dimension = (large.wire (first i)).dimension)
    (secondDim : ∀ i, (small.wire i).dimension = (large.wire (second i)).dimension)
    (operator : UnitaryOperator small.register) :
    UnitaryCircuit.operatorAt small large first firstDim operator =
      UnitaryCircuit.operatorAt small large second secondDim operator := by
  subst second
  rfl

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {control target : Fin ctx.systemCount}
    {one : CInputRef ctx (.unsignedWord 1)} {divisorRef : CInputRef ctx (.unsignedWord width)}
    (physical : OpenRotationPlacement control target one divisorRef)

/-- No spectator, orientation, or phase changes when matching the two actual source ports. -/
lemma placedOpenRotation_eq_rotYRight_ports (environment : oracles.Interpretation)
    (store : Store ctx) {N : Nat} (expansion : OrderExpansion N) (gap : Fin expansion.gaps)
    (oneValue : (store.read one).toNat = 1)
    (divisor : (store.read divisorRef).toNat = OrderPreparation.Runtime.denominator expansion gap)
    (ports : Fin 2 ↪ Fin ctx.systemCount)
    (targetPort : ports 0 = target) (controlPort : ports 1 = control)
    (dimensions : ∀ index, (Gate.OpenControl.layout.wire index).dimension =
      (ctx.quantumLayout.wire (ports index)).dimension) :
    placedOpenRotationOperator physical environment store =
      UnitaryCircuit.operatorAt Gate.OpenControl.layout ctx.quantumLayout ports dimensions
        ((Gate.OpenControl.rotYRight oracles (sourceAngle expansion gap)).matrix environment) := by
  let pair := physical.controlCtx.disjointUnion physical.targetCtx physical.separate
  let left := ContextUnion.leftPosition physical.controlCtx physical.targetCtx physical.separate
    physical.controlWire
  let right := ContextUnion.rightPosition physical.controlCtx physical.targetCtx physical.separate
    physical.targetWire
  let leftDim : (pair.quantumLayout.wire left).dimension = 2 :=
    (ContextUnion.contextUnion_left_dimension physical.controlCtx physical.targetCtx
      physical.separate physical.controlWire).trans physical.controlQubit
  let rightDim : (pair.quantumLayout.wire right).dimension = 2 :=
    (ContextUnion.contextUnion_right_dimension physical.controlCtx physical.targetCtx
      physical.separate physical.targetWire).trans physical.targetQubit
  let distinct : left ≠ right := ContextUnion.contextUnion_positions_ne _ _ physical.separate
    physical.controlWire physical.targetWire
  let localPorts := rotationPorts pair.quantumLayout left right distinct leftDim rightDim
  let reversed := Gate.OpenControl.swappedPosition.trans localPorts
  have samePorts (index : Fin 2) :
      physical.view.sourcePosition ((reversed.trans physical.placement.position) index) =
        ports index := by
    fin_cases index
    · exact physical.targetPosition.trans targetPort.symm
    · exact physical.controlPosition.trans controlPort.symm
  have readback := placedOpenRotation_operator_eq_sourceAngle physical environment store
    expansion gap oneValue divisor
  change placedOpenRotationOperator physical environment store =
    physical.view.liftUnitary (physical.placement.liftUnitary
      ((originalOpenRotation pair.quantumLayout oracles left right distinct leftDim rightDim
        (sourceAngle expansion gap)).matrix environment)) at readback
  refine readback.trans ?_
  rw [ContextEmbedding.liftUnitary_eq_operatorAt,
    originalOpenRotation_eq_rotYRight, UnitaryCircuit.placeAt_matrix,
    UnitaryCircuit.operatorAt_compose]
  exact physical.view.liftUnitary_operatorAt Gate.OpenControl.layout _ ports _ dimensions
    samePorts ((Gate.OpenControl.rotYRight oracles (sourceAngle expansion gap)).matrix environment)

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
