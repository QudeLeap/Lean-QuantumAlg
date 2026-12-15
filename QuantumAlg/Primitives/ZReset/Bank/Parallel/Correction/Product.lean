/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.ZReset.Bank.Parallel.Correction
public import QuantumAlg.Components.Gates.SingleQubit.LayoutEmbedding
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Correction
import all QuantumAlg.Components.Gates.SingleQubit.LayoutEmbedding
import all QuantumAlg.Core.Base.UnitaryCircuit.Layout
import all QuantumAlg.Core.Base.UnitaryCircuit.Physical
import all QuantumAlg.Core.Base.UnitaryCircuit.Tensor
import all QuantumAlg.Core.Base.Layout.Quantum.Embedding.Composition

/-!
# The parallel correction's exact ordered product on an ambient layout

The original tensor construction and the ordered product of native gates
have the same full operator. The physical inclusion may leave any number
of spectator systems, with arbitrary dimensions and input correlations.
-/

namespace QuantumAlg.ZReset.BankParallel.Correction

noncomputable section

open Gate.HadamardLayer QuantumLayout.Embedding

private def castSource {width large : Nat} {first second : QuantumLayout width}
    {ambient : QuantumLayout large} (physical : Nat ↪ Nat) (same : first = second)
    (placement : QuantumLayout.Embedding (second.relabel physical) ambient) :
    QuantumLayout.Embedding (first.relabel physical) ambient :=
  same.symm ▸ placement

private lemma castSource_position {width large : Nat} {first second : QuantumLayout width}
    {ambient : QuantumLayout large} (physical : Nat ↪ Nat) (same : first = second)
    (placement : QuantumLayout.Embedding (second.relabel physical) ambient)
    (index : Fin width) :
    (castSource physical same placement).position index = placement.position index := by
  cases same
  rfl

private lemma lift_cast {width large : Nat} {first second : QuantumLayout width}
    {ambient : QuantumLayout large} {oracles : OracleModel}
    (physical : Nat ↪ Nat) (same : first = second)
    (placement : QuantumLayout.Embedding (second.relabel physical) ambient)
    (body : UnitaryCircuit AlgorithmGate.model oracles first)
    (environment : oracles.Interpretation) :
    placement.liftOperator ((body.castLayout same).matrix environment) =
      (castSource physical same placement).liftOperator (body.matrix environment) := by
  cases same
  rfl

private lemma reverseProduct_append {R : Register} (operators : List (UnitaryOperator R))
    (last : UnitaryOperator R) :
    (operators ++ [last]).foldr (fun operation accumulated => accumulated * operation) 1 =
      last * operators.foldr (fun operation accumulated => accumulated * operation) 1 := by
  induction operators with
  | nil => simp only [List.nil_append, List.foldr_cons, List.foldr_nil, one_mul, mul_one]
  | cons first rest ih =>
      simp only [List.cons_append, List.foldr_cons, ih, mul_assoc]

/-- The original parallel X layer equals its full native product at the actual ambient wires. -/
lemma layer_lift_nativeProduct {large : Nat} (ambient : QuantumLayout large)
    (oracles : OracleModel) (physical : Nat ↪ Nat) (width : Nat)
    (placement : QuantumLayout.Embedding ((layout width).relabel physical) ambient)
    (selected : Fin width → Bool) (environment : oracles.Interpretation) :
    placement.liftOperator ((layer oracles width selected).matrix environment) =
      (List.ofFn fun index : Fin width =>
        if selected index then
          (Gate.singleQubitAt ambient oracles Gate.XOp (placement.position index)
            (congrArg QuantumWire.dimension (placement.wire_eq index))).matrix environment
        else 1).foldr (fun operation accumulated => accumulated * operation) 1 := by
  induction width with
  | zero =>
      change placement.liftOperator 1 = _
      rw [embedding_liftOperator_one]
      rfl
  | succ width ih =>
      let combined := castSource physical (hadamardLayer_layout_append width) placement
      let leftPlacement := compose
        ((QuantumLayout.appendLeftEmbedding (layout width) (lastLayout width)
          (hadamardLayer_layout_disjoint width)).relabel physical) combined
      let rightPlacement := compose
        ((QuantumLayout.appendRightEmbedding (layout width) (lastLayout width)
          (hadamardLayer_layout_disjoint width)).relabel physical) combined
      have prefix_position (index : Fin width) :
          leftPlacement.position index = placement.position index.castSucc := by
        change combined.position (Fin.castAdd 1 index) = _
        rw [castSource_position]
        rfl
      have suffix_position : rightPlacement.position 0 = placement.position (Fin.last width) := by
        change combined.position (Fin.natAdd width 0) = _
        rw [castSource_position]
        rfl
      have lastMatrix : rightPlacement.liftOperator
          ((last oracles width (selected (Fin.last width))).matrix environment) =
          if selected (Fin.last width) then
            (Gate.singleQubitAt ambient oracles Gate.XOp (placement.position (Fin.last width))
              (congrArg QuantumWire.dimension (placement.wire_eq (Fin.last width)))).matrix
                environment else 1 := by
        cases choice : selected (Fin.last width) with
        | false =>
            change rightPlacement.liftOperator 1 = 1
            exact embedding_liftOperator_one rightPlacement
        | true =>
            change rightPlacement.liftOperator
              ((Gate.singleQubitAt ((lastLayout width).relabel physical) oracles Gate.XOp 0
                rfl).matrix environment) = _
            simpa only [suffix_position, ↓reduceIte] using
              Gate.singleQubitAt_layoutEmbedding_matrix rightPlacement oracles Gate.XOp 0 rfl
                environment
      rw [layer, lift_cast]
      change combined.liftOperator
        (((QuantumLayout.appendRightEmbedding (layout width) (lastLayout width)
          (hadamardLayer_layout_disjoint width)).relabel physical).liftOperator
            ((last oracles width (selected (Fin.last width))).matrix environment) *
          ((QuantumLayout.appendLeftEmbedding (layout width) (lastLayout width)
            (hadamardLayer_layout_disjoint width)).relabel physical).liftOperator
              ((layer oracles width (fun index => selected index.castSucc)).matrix environment)) = _
      rw [embedding_lift_mul]
      refine (congrArg₂ (· * ·)
        (embedding_lift_compose _ combined _)
        (embedding_lift_compose _ combined _)).trans ?_
      change rightPlacement.liftOperator _ * leftPlacement.liftOperator _ = _
      rw [lastMatrix, ih leftPlacement (fun index => selected index.castSucc)]
      rw [List.ofFn_succ_last, reverseProduct_append]
      congr 1
      congr 1
      apply congrArg List.ofFn
      funext index
      cases selected index.castSucc with
      | false => rfl
      | true =>
          have same :
              (⟨leftPlacement.position index,
                congrArg QuantumWire.dimension (leftPlacement.wire_eq index)⟩ :
                  {wire : Fin large // (ambient.wire wire).dimension = 2}) =
                ⟨placement.position index.castSucc,
                  congrArg QuantumWire.dimension (placement.wire_eq index.castSucc)⟩ :=
            Subtype.ext (prefix_position index)
          exact congrArg
            (fun wire : {wire : Fin large // (ambient.wire wire).dimension = 2} =>
              (Gate.singleQubitAt ambient oracles Gate.XOp wire.val wire.property).matrix
                environment) same

end

end QuantumAlg.ZReset.BankParallel.Correction
