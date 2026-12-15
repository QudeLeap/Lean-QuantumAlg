/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.Select
import all QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Core.Execution.Classical.Pushforward
import all QuantumAlg.Core.Execution.Circuit
import all QuantumAlg.Core.Execution.Context.Layout.Unitary

/-! # One native CNOT selected by the first active bit in each fixed interval -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskPair

open Execution

noncomputable section

variable {Data : Type} {encoding : BinaryLabelEncoding Data}
  {ctx : RuntimeCtx .quantum} {oracles : OracleModel} {services : ClassicalOracleModel}
  {leftWidth rightWidth : Nat}

private abbrev Model (oracles : OracleModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

private abbrev Fixed (ctx : RuntimeCtx .quantum) (oracles : OracleModel)
    (services : ClassicalOracleModel) :=
  Circuit (Model oracles services) ctx ctx false

variable (physical : QubitLayout encoding.width)
  (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (leftBit : Fin leftWidth → EncodedBit encoding) (rightBit : Fin rightWidth → EncodedBit encoding)
  (apart : ∀ left right, (leftBit left).wire ≠ (rightBit right).wire)
  (leftFlag : Fin leftWidth → CInputRef ctx .bit) (rightFlag : Fin rightWidth → CInputRef ctx .bit)

private abbrev skip : Fixed ctx oracles services :=
  .unitary (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout)

private abbrev flipProgram (left : Fin leftWidth) (right : Fin rightWidth) :
    UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout :=
  unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    ((GateSpec.cnot (leftBit left) (rightBit right) (apart left right)).program physical oracles)

private abbrev flip (left : Fin leftWidth) (right : Fin rightWidth) : Fixed ctx oracles services :=
  .unitary (flipProgram physical sameWires leftBit rightBit apart left right)

private def unitPath (program : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout) :
    (Circuit.unitary (allowAllocation := false) (operations := BitWord.model)
      (classicalOracles := services) program).Path := by
  change Unit
  exact ()

private def leftPositions (width : Nat) : List (Fin width) := List.ofFn id

private def rightCode (left : Fin leftWidth) : Fixed ctx oracles services :=
  MaskSelection.code rightFlag (flip physical sameWires leftBit rightBit apart left)
    (skip (ctx := ctx)) (leftPositions rightWidth)

/-- The stored tree selects its fixed local CNOT, or identity when either child is empty. -/
def code : Fixed ctx oracles services :=
  MaskSelection.code leftFlag (rightCode physical sameWires leftBit rightBit apart rightFlag)
    (skip (ctx := ctx)) (leftPositions leftWidth)

private def rightRecord (left : Fin leftWidth) (store : Store ctx) :
    Store ctx × (rightCode (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart rightFlag left).Path :=
  MaskSelection.record rightFlag (flip physical sameWires leftBit rightBit apart left)
    (skip (ctx := ctx)) (fun right entry =>
      (entry, unitPath (flipProgram physical sameWires leftBit rightBit apart left right)))
    (fun entry => (entry, unitPath (UnitaryCircuit.identity _ _ _)))
    (leftPositions rightWidth) store

/-- All chosen arms are retained in the actual complete path. -/
def record (store : Store ctx) :
    Store ctx × (code (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart leftFlag rightFlag).Path :=
  MaskSelection.record leftFlag (rightCode physical sameWires leftBit rightBit apart rightFlag)
    (skip (ctx := ctx)) (rightRecord physical sameWires leftBit rightBit apart rightFlag)
    (fun entry => (entry, unitPath (UnitaryCircuit.identity _ _ _)))
    (leftPositions leftWidth) store

private def identityOperator (oracles : OracleModel) (environment : oracles.Interpretation) :
    UnitaryOperator ctx.register :=
  (UnitaryCircuit.identity AlgorithmGate.model oracles ctx.quantumLayout).matrix environment

private def flipOperator (environment : oracles.Interpretation)
    (left : Fin leftWidth) (right : Fin rightWidth) : UnitaryOperator ctx.register :=
  (unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
    ((GateSpec.cnot (leftBit left) (rightBit right) (apart left right)).program
      physical oracles)).matrix environment

private def rightOperator (environment : oracles.Interpretation)
    (left : Fin leftWidth) (store : Store ctx) : UnitaryOperator ctx.register :=
  MaskSelection.operator rightFlag (fun right _ =>
    flipOperator physical sameWires leftBit rightBit apart environment left right)
    (fun _ => identityOperator (ctx := ctx) oracles environment)
    store (leftPositions rightWidth)

/-- Interpret the chosen fixed arm on the actual incoming bits. -/
def operator (environment : oracles.Interpretation) (store : Store ctx) :
    UnitaryOperator ctx.register :=
  MaskSelection.operator leftFlag
    (rightOperator physical sameWires leftBit rightBit apart rightFlag environment)
    (fun _ => identityOperator (ctx := ctx) oracles environment)
    store (leftPositions leftWidth)

private lemma unitary_execute
    (environment : (Model oracles services).Environment)
    (program : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord (Circuit.unitary (allowAllocation := false) program)
      (fun store => (store, unitPath program)) (fun _ => program.matrix environment.quantum)
      environment Reference state := by
  unfold Circuit.ExecutesStoreUnitaryRecord
  refine (Circuit.execute_unitary (allowAllocation := false) environment state program).trans ?_
  exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- The original arbitrary Reference and every history block see the selected physical CNOT. -/
lemma execute_record (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code physical sameWires leftBit rightBit apart leftFlag rightFlag)
      (record physical sameWires leftBit rightBit apart leftFlag rightFlag)
      (operator physical sameWires leftBit rightBit apart leftFlag rightFlag environment.quantum)
      environment Reference state := by
  have idle (Ref : Register) {Prior : Type} [Fintype Prior]
      (previous : State ctx Ref (services.HiddenState × Prior)) :
      Circuit.ExecutesStoreUnitaryRecord (skip (ctx := ctx))
        (fun store => (store, unitPath (UnitaryCircuit.identity _ _ _)))
        (fun _ => identityOperator (ctx := ctx) oracles environment.quantum)
        environment Ref previous :=
    unitary_execute environment _ Ref previous
  have rightLaw (left : Fin leftWidth) (Ref : Register) {Prior : Type} [Fintype Prior]
      (previous : State ctx Ref (services.HiddenState × Prior)) :
      Circuit.ExecutesStoreUnitaryRecord
        (rightCode physical sameWires leftBit rightBit apart rightFlag left)
        (rightRecord physical sameWires leftBit rightBit apart rightFlag left)
        (rightOperator physical sameWires leftBit rightBit apart rightFlag environment.quantum left)
        environment Ref previous := by
    exact MaskSelection.execute_record _ _ _ _ _ _ _ environment
      (fun _ next {_} _ previous => unitary_execute environment _ next previous)
      idle (leftPositions rightWidth) Ref previous
  exact MaskSelection.execute_record _ _ _ _ _ _ _ environment rightLaw idle
    (leftPositions leftWidth) Reference state

private lemma record_store (store : Store ctx) :
    (record (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart leftFlag rightFlag store).1 = store := by
  apply MaskSelection.record_store
  · intro left entry
    apply MaskSelection.record_store <;> intros <;> rfl
  · intro entry
    rfl

/-- The interval CNOT changes no classical cell, including its own mask operands. -/
lemma execute_unchanged (environment : (Model oracles services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    Circuit.ExecutesStoreUnitaryRecord
      (code physical sameWires leftBit rightBit apart leftFlag rightFlag)
      (fun store => (store, (record physical sameWires leftBit rightBit apart
        leftFlag rightFlag store).2))
      (operator physical sameWires leftBit rightBit apart leftFlag rightFlag environment.quantum)
      environment Reference state := by
  have actual := execute_record physical sameWires leftBit rightBit apart leftFlag rightFlag
    environment Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord at actual ⊢
  refine actual.trans ?_
  apply ExecutionState.executionState_mapClassical_congr
  funext entry
  dsimp only
  rw [record_store]

/-- Either stored branch takes at most one native quantum step. -/
lemma quantumTime_le
    (path : (code (oracles := oracles) (services := services)
      physical sameWires leftBit rightBit apart leftFlag rightFlag).Path) :
    (code physical sameWires leftBit rightBit apart leftFlag rightFlag).quantumTime path ≤ 1 := by
  have idle : ∀ path : (skip (ctx := ctx) (oracles := oracles) (services := services)).Path,
      (skip (ctx := ctx)).quantumTime path ≤ 1 := by
    intro path
    change 0 ≤ 1
    exact Nat.zero_le 1
  have chosen (left : Fin leftWidth) (right : Fin rightWidth)
      (path : (flip (oracles := oracles) (services := services)
        physical sameWires leftBit rightBit apart left right).Path) :
      (flip physical sameWires leftBit rightBit apart left right).quantumTime path ≤ 1 := by
    change DepthExpr.depthEval Resource.Event.quantumDuration
      ((unitaryOfEqualWires physical.toQuantum ctx.quantumLayout sameWires
        ((GateSpec.cnot (leftBit left) (rightBit right) (apart left right)).program
        physical oracles)).eventDepth BitWord.model services) ≤ 1
    rw [unitaryOfEqualWires_depth]
    exact Nat.le_refl 1
  exact MaskSelection.quantumTime_le _ _ _ (leftPositions leftWidth) 1
    (fun left => MaskSelection.quantumTime_le _ _ _ (leftPositions rightWidth) 1 (chosen left) idle)
    idle path

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskPair
