/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Teleportation.Parallel.Feedback.Cells
import all QuantumAlg.Algorithms.Teleportation.Parallel.Native.Words
import Mathlib.Data.Fin.Tuple.Basic

/-!
# A bijection of the complete original and fixed-bank correction paths

Every leaf retains its actual selected unitary arm. The two complete tree
paths encode exactly Alice's two finite results per block, in their original
order. The correspondence is bijective on all paths, including paths with
zero weight.
-/

namespace QuantumAlg.QuantumTeleportation.Parallel.Feedback

open Execution Gate.ClassicalMask

noncomputable section

private def sumBit : (Unit ⊕ Unit) ≃ Bool where
  toFun
    | .inl _ => true
    | .inr _ => false
  invFun value := if value then .inl () else .inr ()
  left_inv value := by rcases value with ⟨⟨⟩⟩ | ⟨⟨⟩⟩ <;> rfl
  right_inv value := by cases value <;> rfl

private lemma tailKeys (count : Nat) (block : Fin count) (selected : List (Fin count))
    (keys : ((entries count (block :: selected)).map RuntimeEntry.key).Nodup) :
    ((entries count selected).map RuntimeEntry.key).Nodup := by
  have parts : ((Block.context count block).keys ++
      (entries count selected).map RuntimeEntry.key).Nodup := by
    simpa only [entries, List.flatMap_cons, List.map_append,
      Block.context, RuntimeCtx.ofEntries, RuntimeCtx.keys] using keys
  exact (List.nodup_append'.mp parts).2.1

private lemma tailPhysical (count : Nat) (block : Fin count) (selected : List (Fin count))
    (physical : (((entries count (block :: selected)).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) :
    (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup := by
  have parts : ((Block.context count block).physicalIdx ++
      ((entries count selected).flatMap RuntimeEntry.quantumWires).map
        QuantumWire.identity).Nodup := by
    simpa only [entries, List.flatMap_cons, List.flatMap_append, List.map_append,
      Block.context, RuntimeCtx.ofEntries, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires]
      using physical
  exact (List.nodup_append'.mp parts).2.1

private lemma tailSeparate (count : Nat) (block : Fin count) (selected : List (Fin count))
    (keys : ((entries count (block :: selected)).map RuntimeEntry.key).Nodup)
    (physical : (((entries count (block :: selected)).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) :
    RuntimeCtx.StorageDisjoint (Block.context count block)
      (partitionContext count selected (tailKeys count block selected keys)
        (tailPhysical count block selected physical)) := by
  apply (RuntimeCtx.storageDisjoint_iff_listDisjoint _ _).mpr
  have keyParts : ((Block.context count block).keys ++
      (entries count selected).map RuntimeEntry.key).Nodup := by
    simpa only [entries, List.flatMap_cons, List.map_append,
      Block.context, RuntimeCtx.ofEntries, RuntimeCtx.keys] using keys
  have physicalParts : ((Block.context count block).physicalIdx ++
      ((entries count selected).flatMap RuntimeEntry.quantumWires).map
        QuantumWire.identity).Nodup := by
    simpa only [entries, List.flatMap_cons, List.flatMap_append, List.map_append,
      Block.context, RuntimeCtx.ofEntries, RuntimeCtx.physicalIdx, RuntimeCtx.quantumWires]
      using physical
  exact ⟨(List.nodup_append'.mp keyParts).2.2, (List.nodup_append'.mp physicalParts).2.2⟩

private def partitionPathEquiv (count : Nat) :
    (selected : List (Fin count)) →
    (keys : ((entries count selected).map RuntimeEntry.key).Nodup) →
    (physical : (((entries count selected).flatMap RuntimeEntry.quantumWires).map
      QuantumWire.identity).Nodup) →
    (side : Fin 2) → (operator : UnitaryOperator (Qubits 1)) →
    (oracles : OracleModel) → (operations : ClassicalOpModel) →
    (services : ClassicalOracleModel) →
    ((partitionTree count selected keys physical side).nativeCode
      operator oracles operations services).Path ≃ (Fin selected.length → Bool)
  | [], _, _, _, _, _, _, _ =>
      show Unit ≃ (Fin 0 → Bool) from
        { toFun := fun _ => Fin.elim0
          invFun := fun _ => ()
          left_inv := fun value => by cases value; rfl
          right_inv := fun _ => funext (fun index => Fin.elim0 index) }
  | block :: selected, keys, physical, side, operator, oracles, operations, _services =>
      (sumBit.prodCongr
        (partitionPathEquiv count selected (tailKeys count block selected keys)
          (tailPhysical count block selected physical) side operator oracles operations
            .empty)).trans
        (Fin.consEquiv (fun _ : Fin (selected.length + 1) => Bool))

private def orderedBlockIndex (count : Nat) : Fin (blocks count).length ≃ Fin count :=
  finCongr (by exact List.length_ofFn)

/-- All actual paths of one bank correspond to all finite bit assignments on its original blocks. -/
def bankPathEquiv (count : Nat) (side : Fin 2) (operator : UnitaryOperator (Qubits 1))
    (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ((tree count side).nativeCode operator oracles operations services).Path ≃ (Fin count → Bool) :=
  (partitionPathEquiv count (blocks count) _ _ side operator oracles operations services).trans
    (Equiv.arrowCongr (orderedBlockIndex count) (Equiv.refl Bool))

private lemma finiteBit_recover (value : Fin 2) :
    (if decide (value = 1) then (1 : Fin 2) else 0) = value := by
  fin_cases value <;> decide

private lemma outcomePair_recover
    (value : CShape.Value (.product (.finite 2) (.finite 2))) :
    CShape.Value.product
        (.finite (if decide (value.first.toFin = 1) then 1 else 0))
        (.finite (if decide (value.second.toFin = 1) then 1 else 0)) = value := by
  cases value with
  | product first second =>
      cases first with
      | finite first =>
          cases second with
          | finite second =>
              change CShape.Value.product
                  (.finite (if decide (first = 1) then 1 else 0))
                  (.finite (if decide (second = 1) then 1 else 0)) =
                CShape.Value.product (.finite first) (.finite second)
              exact congrArg₂
                (fun (left right : Fin 2) => CShape.Value.product
                  (.finite (cardinality := 2) left) (.finite (cardinality := 2) right))
                (finiteBit_recover first) (finiteBit_recover second)

private def outcomeBits (count : Nat) :
    ((Fin count → Bool) × (Fin count → Bool)) ≃ CShape.Value (resultShape count) where
  toFun bits := .fixedVector fun block =>
    .product (.finite (if bits.2 block then 1 else 0))
      (.finite (if bits.1 block then 1 else 0))
  invFun value :=
    (fun block => decide ((value.get block).second.toFin = 1),
      fun block => decide ((value.get block).first.toFin = 1))
  left_inv bits := by
    apply Prod.ext
    · funext block
      change decide ((if bits.1 block then (1 : Fin 2) else 0) = 1) = bits.1 block
      cases bits.1 block <;> rfl
    · funext block
      change decide ((if bits.2 block then (1 : Fin 2) else 0) = 1) = bits.2 block
      cases bits.2 block <;> rfl
  right_inv value := by
    cases value with
    | fixedVector values =>
        apply congrArg CShape.Value.fixedVector
        funext block
        exact outcomePair_recover (values block)

/-- The historical path records the selected stored result and the unitary's unique path. -/
private abbrev OriginalCorrectionPath (count : Nat) :=
  Sigma fun _ : CShape.Value (resultShape count) => Unit

private def originalValuePath (count : Nat) :
    CShape.Value (resultShape count) ≃ OriginalCorrectionPath count where
  toFun value := ⟨value, ()⟩
  invFun path := path.1
  left_inv _ := rfl
  right_inv path := by rcases path with ⟨value, ⟨⟩⟩; rfl

/-- The two real bank paths bijectively match every path of the original correction branch. -/
def originalPathEquiv (count : Nat) :
    (code count .empty .empty .empty).Path ≃ OriginalCorrectionPath count :=
  ((bankPathEquiv count 1 Gate.XOp .empty .empty .empty).prodCongr
    (bankPathEquiv count 0 Gate.ZOp .empty .empty .empty)).trans
      ((outcomeBits count).trans (originalValuePath count))

end

end QuantumAlg.QuantumTeleportation.Parallel.Feedback
