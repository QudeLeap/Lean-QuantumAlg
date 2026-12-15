/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Ports
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Placement
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Tensor
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Placement
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Placement

/-! # Returning from the actual view recovers the original phase-wire operator -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open QuantumLayout Execution UnitaryCircuit OrderPreparation.Runtime

noncomputable section

variable (geometry : Geometry) {ctx : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (entry : ctx.entries = before ++ .ownedLayout key geometry.layout :: after)

private def originalPhasePorts : Fin (geometry.phaseWidth + geometry.phaseWidth) ↪
    Fin ctx.systemCount :=
  let target := originalTarget geometry before after key entry
  ⟨target.contextPosition, target.ownedTarget_contextPosition_injective⟩

private lemma originalPhaseWire (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
    ctx.quantumLayout.wire (originalPhasePorts geometry before after key entry index) =
      geometry.layout.wire (Fin.castAdd geometry.orderWidth index) :=
  (originalTarget geometry before after key entry).ownedTarget_contextPosition_wire index

private lemma originalPhaseDimensions
    (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
    (geometry.exponentLayout.wire index).dimension =
      (ctx.quantumLayout.wire
        (originalPhasePorts geometry before after key entry index)).dimension :=
  ((congrArg QuantumWire.dimension (originalPhaseWire geometry before after key entry index)).trans
    (geometryQubit geometry _)).symm

private lemma viewPhasePorts_restore (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
    let opened := scopeOfPhases geometry before after key entry
    opened.view.sourcePosition (viewPhasePorts geometry before after key entry index) =
      originalPhasePorts geometry before after key entry index := by
  let opened := scopeOfPhases geometry before after key entry
  change opened.view.sourcePosition (viewPhasePorts geometry before after key entry index) = _
  apply ctx.quantumLayout.position_eq_of_identity_eq
  have actual := opened.view.sourcePosition_wire
    (viewPhasePorts geometry before after key entry index)
  exact congrArg QuantumWire.identity (actual.trans
    ((viewPhasePorts_wire geometry before after key entry index).trans
      (originalPhaseWire geometry before after key entry index).symm))

/-- Regrouping and restoring the two real banks preserves the exact operator beside spectators. -/
lemma viewPhaseOperator_restores
    (operator : UnitaryOperator
      geometry.exponentLayout.register) :
    let opened := scopeOfPhases geometry before after key entry
    opened.view.liftUnitary
      (operatorAt geometry.exponentLayout
        opened.viewed.quantumLayout (viewPhasePorts geometry before after key entry)
          (fun index => ((congrArg QuantumWire.dimension
            (viewPhasePorts_wire geometry before after key entry index)).trans
              (geometryQubit geometry _)).symm) operator) =
      operatorAt geometry.exponentLayout ctx.quantumLayout
        (originalPhasePorts geometry before after key entry)
        (originalPhaseDimensions geometry before after key entry) operator :=
  (scopeOfPhases geometry before after key entry).view.liftUnitary_operatorAt
    geometry.exponentLayout
    (viewPhasePorts geometry before after key entry) (originalPhasePorts geometry before after key
      entry) _ (originalPhaseDimensions geometry before after key entry)
    (viewPhasePorts_restore geometry before after key entry) operator

private def phaseWorkspaceWord
    (word : UnitaryCircuit AlgorithmGate.model geometry.oracleModel
      geometry.exponentLayout) :
    UnitaryCircuit AlgorithmGate.model geometry.oracleModel geometry.layout :=
  UnitaryCircuit.tensor word
    (UnitaryCircuit.identity AlgorithmGate.model geometry.oracleModel geometry.workspaceLayout)
    geometry.layout_disjoint

/-- Placing the phase pair in the actual owned bank equals the same native tensor with identity. -/
lemma originalPhaseOperator_eq_native
    (same : geometry.layout.wires = ctx.quantumLayout.wires)
    (environment : geometry.oracleModel.Interpretation)
    (word : UnitaryCircuit AlgorithmGate.model geometry.oracleModel
      geometry.exponentLayout) :
    operatorAt geometry.exponentLayout ctx.quantumLayout
      (originalPhasePorts geometry before after key entry)
      (originalPhaseDimensions geometry before after key entry) (word.matrix environment) =
      (unitaryOfEqualWires geometry.layout ctx.quantumLayout same
        (phaseWorkspaceWord geometry word)).matrix environment := by
  let first : QuantumLayout.Embedding geometry.exponentLayout geometry.layout :=
    QuantumLayout.appendLeftEmbedding geometry.exponentLayout geometry.workspaceLayout
      geometry.layout_disjoint
  let placed := equalWiresPlacement geometry.layout ctx.quantumLayout same
  let operator := word.matrix environment
  have expanded : ((phaseWorkspaceWord geometry word).matrix environment) =
      first.liftOperator operator := by
    let idle := UnitaryCircuit.identity AlgorithmGate.model geometry.oracleModel
      geometry.workspaceLayout
    refine (UnitaryCircuit.tensor_embedded_matrix word idle geometry.layout_disjoint
      environment).trans ?_
    rw [show idle.matrix environment = 1 from UnitaryCircuit.identity_matrix environment,
      QuantumLayout.Embedding.embedding_liftOperator_one, one_mul]
    rfl
  have firstDims (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
      (geometry.exponentLayout.wire index).dimension =
        (geometry.layout.wire (first.position index)).dimension :=
    congrArg QuantumWire.dimension (first.wire_eq index).symm
  have outerDim (index : Fin geometry.qubitCount) :
      (geometry.layout.wire index).dimension =
        (ctx.quantumLayout.wire (placed.position index)).dimension :=
    congrArg QuantumWire.dimension (placed.wire_eq index).symm
  have ports : first.position.trans placed.position =
      originalPhasePorts geometry before after key entry := by
    apply Function.Embedding.ext
    intro index
    apply ctx.quantumLayout.position_eq_of_identity_eq
    have corresponding := placed.wire_eq (first.position index)
    exact congrArg QuantumWire.identity
      (corresponding.trans (originalPhaseWire geometry before after key entry index).symm)
  symm
  unfold unitaryOfEqualWires
  rw [UnitaryCircuit.embed_matrix, expanded]
  change placed.liftOperator (first.liftOperator operator) = _
  refine (operatorAt_of_embedding _ _ placed outerDim (first.liftOperator operator)).trans ?_
  have inner := operatorAt_of_embedding _ _ first firstDims operator
  refine (congrArg (operatorAt geometry.layout ctx.quantumLayout placed.position outerDim)
    inner).trans ?_
  exact (operatorAt_compose geometry.exponentLayout geometry.layout ctx.quantumLayout
    first.position placed.position firstDims outerDim operator).trans
    (operatorAt_congr_ports _ _ ports _ _ _)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
