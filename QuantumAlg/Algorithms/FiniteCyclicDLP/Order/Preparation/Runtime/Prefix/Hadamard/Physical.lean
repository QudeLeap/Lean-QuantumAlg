/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Prefix.Hadamard.Record
import all QuantumAlg.Components.Gates.ClassicalMask.Operator.Physical

/-! # Each actual parallel paid Hadamard acts at the original physical position -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution Gate.ClassicalMask

noncomputable section

private lemma hadamard_treeOperator {oracles : OracleModel} (environment : oracles.Interpretation)
    {ctx : RuntimeCtx .quantum} (tree : Tree ctx) (store : Store ctx) :
    treeOperator environment tree store =
      Tree.selectedOperatorWith Gate.HOp environment tree store := by
  induction tree with
  | empty _ => rfl
  | leaf input wire qubit =>
    by_cases selected : input.isSet store
    · simp only [treeOperator, Tree.selectedOperatorWith, selected, ↓reduceIte]
    · simp only [treeOperator, Tree.selectedOperatorWith, selected, Bool.false_eq_true,
        ↓reduceIte, UnitaryCircuit.identity_matrix]
  | pair separate first second firstEq secondEq =>
    simp only [treeOperator, Tree.selectedOperatorWith, firstEq, secondEq]
    rfl

/-- No position or spectator changes when evaluating the actual prepared low-H flags. -/
lemma Bank.lowHadamards_eq_maskedProduct {ctx : RuntimeCtx .quantum} {width : Nat}
    {oracles : OracleModel} (bank : Bank ctx width)
    (environment : oracles.Interpretation) (store : Store ctx) :
    bank.lowHadamards.operator environment store =
      Gate.maskedProduct ctx.quantumLayout oracles Gate.HOp bank.position bank.qubit
        (fun index => (store.read (readBit (bank.prefixFlags index).h)).toBool) environment := by
  let layer := bank.lowHadamards
  let flags (index : Fin (width + 1)) :=
    (store.read (.storage (workspaceBit layer.cells index).toCStorageRef)).toBool
  have native : layer.operator environment store =
      Gate.maskedProduct ctx.quantumLayout oracles Gate.HOp layer.target.contextPosition
        layer.target.ownedTarget_contextPosition_qubit flags environment := by
    let view := layer.target.sliceView
    let scopes := layerPlacement layer
    let live := (scopes.store (view.store store)).1
    have physical := hadamard_treeOperator environment
      (allocatedTree layer.target layer.cells layer.distinct) live
    refine (congrArg (view.liftUnitary ∘ scopes.liftUnitary) physical).trans ?_
    exact allocatedSelectedOperatorWith_eq_maskedProduct Gate.HOp layer.target layer.cells
      layer.distinct environment store
  have physical (index : Fin (width + 1)) : layer.target.contextPosition index =
      bank.position index := by
    apply layer.target.ownedTarget_contextPosition_unique
    exact congrArg QuantumWire.identity (bank.hadamardWires index)
  rw [native, Gate.maskedProduct_congr ctx.quantumLayout oracles Gate.HOp
    layer.target.contextPosition bank.position _ bank.qubit physical]
  have reads : flags = (fun index => (store.read (readBit (bank.prefixFlags index).h)).toBool) := by
    funext index
    unfold flags readBit
    rw [bank.hadamardFlags index]
  rw [reads]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
