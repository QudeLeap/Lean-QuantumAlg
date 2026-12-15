/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.GatePlacement
import all QuantumAlg.Core.Execution.Context.Embedding.Unitary.Placement
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement.Composition

/-! # Actual context and equal-wire placement preserve the native CNOT locations -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

variable {localCtx caller : RuntimeCtx .quantum}

private def physicalPlacement (placement : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (placement.position index) =
      localCtx.quantumLayout.wire index) :
    QuantumLayout.Embedding localCtx.quantumLayout caller.quantumLayout :=
  ⟨placement.position, keeps⟩

/-- The actual stored-record lift is the same native physical embedding. -/
lemma liftUnitary_eq_physicalPlacement (placement : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (placement.position index) =
      localCtx.quantumLayout.wire index)
    (operator : UnitaryOperator localCtx.register) :
    placement.liftUnitary operator = (physicalPlacement placement keeps).liftOperator operator :=
  (placement.liftUnitary_eq_operatorAt operator).trans
    (UnitaryCircuit.operatorAt_of_embedding _ _ (physicalPlacement placement keeps)
      (fun index => (placement.contextEmbedding_position_dimension index).symm) operator).symm

/-- Product and identity transport extend independent physical gate words without new gates. -/
lemma liftUnitary_mul_of_wires (placement : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (placement.position index) =
      localCtx.quantumLayout.wire index) (first second : UnitaryOperator localCtx.register) :
    placement.liftUnitary (first * second) =
      placement.liftUnitary first * placement.liftUnitary second := by
  simp only [liftUnitary_eq_physicalPlacement placement keeps,
    QuantumLayout.Embedding.embedding_lift_mul]

lemma liftUnitary_one_of_wires (placement : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (placement.position index) =
      localCtx.quantumLayout.wire index) :
    placement.liftUnitary (1 : UnitaryOperator localCtx.register) = 1 := by
  rw [liftUnitary_eq_physicalPlacement placement keeps,
    QuantumLayout.Embedding.embedding_liftOperator_one]

/-- A native CNOT keeps the original pair order in the complete caller matrix. -/
lemma liftUnitary_cnotAt (placement : ContextEmbedding localCtx caller)
    (keeps : ∀ index, caller.quantumLayout.wire (placement.position index) =
      localCtx.quantumLayout.wire index) (oracles : OracleModel)
    (control output : Fin localCtx.systemCount) (different : control ≠ output)
    (controlQubit : (localCtx.quantumLayout.wire control).dimension = 2)
    (targetQubit : (localCtx.quantumLayout.wire output).dimension = 2)
    (environment : oracles.Interpretation) :
    placement.liftUnitary
      ((Gate.cnotAt localCtx.quantumLayout oracles control output different
        controlQubit targetQubit).matrix environment) =
      (Gate.cnotAt caller.quantumLayout oracles (placement.position control)
        (placement.position output) (fun equal => different (placement.position.injective equal))
        ((placement.contextEmbedding_position_dimension control).trans controlQubit)
        ((placement.contextEmbedding_position_dimension output).trans targetQubit)).matrix
          environment := by
  rw [liftUnitary_eq_physicalPlacement placement keeps]
  exact cnotAt_layoutEmbedding_matrix (physicalPlacement placement keeps) oracles
    control output different controlQubit targetQubit environment

/-- Equal-wire transport of the interval's quantum syntax leaves the actual CNOT on those wires. -/
lemma equalWires_cnotAt_matrix {small large : Nat}
    (source : QuantumLayout small) (target : QuantumLayout large)
    (same : source.wires = target.wires) (oracles : OracleModel)
    (control output : Fin small) (different : control ≠ output)
    (controlQubit : (source.wire control).dimension = 2)
    (targetQubit : (source.wire output).dimension = 2)
    (environment : oracles.Interpretation) :
    (unitaryOfEqualWires source target same
      (Gate.cnotAt source oracles control output different controlQubit targetQubit)).matrix
        environment =
      (Gate.cnotAt target oracles ((positionsOfEqualWires source target same) control)
        ((positionsOfEqualWires source target same) output)
        (fun equal => different ((positionsOfEqualWires source target same).injective equal))
        ((congrArg QuantumWire.dimension
          (wireAtCorrespondingPosition source target same control)).trans controlQubit)
        ((congrArg QuantumWire.dimension
          (wireAtCorrespondingPosition source target same output)).trans targetQubit)).matrix
          environment :=
  cnotAt_layoutEmbedding_matrix (equalWiresPlacement source target same) oracles
    control output different controlQubit targetQubit environment

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
