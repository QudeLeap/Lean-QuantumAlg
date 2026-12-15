/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Gates.SingleQubit.Placement
import Mathlib.Data.List.FinRange

/-! # Full matrices of finite masked products on physical qubits -/

namespace QuantumAlg.Gate

noncomputable section

/-- The ordered product retains identity at every unselected position. -/
def maskedProduct {count width : Nat} (layout : QuantumLayout count) (oracles : OracleModel)
    (operator : UnitaryOperator (Qubits 1)) (position : Fin width → Fin count)
    (qubit : ∀ index, (layout.wire (position index)).dimension = 2)
    (mask : Fin width → Bool) (environment : oracles.Interpretation) :
    UnitaryOperator layout.register :=
  (List.ofFn fun index => if mask index then
    (singleQubitAt layout oracles operator (position index) (qubit index)).matrix environment
    else 1).foldr (fun operation accumulated => accumulated * operation) 1

/-- Two lists of identical actual target positions have identical full masked matrices. -/
lemma maskedProduct_congr {count width : Nat} (layout : QuantumLayout count)
    (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (first second : Fin width → Fin count)
    (firstQubit : ∀ index, (layout.wire (first index)).dimension = 2)
    (secondQubit : ∀ index, (layout.wire (second index)).dimension = 2)
    (same : ∀ index, first index = second index)
    (mask : Fin width → Bool) (environment : oracles.Interpretation) :
    maskedProduct layout oracles operator first firstQubit mask environment =
      maskedProduct layout oracles operator second secondQubit mask environment := by
  have equal : first = second := funext same
  cases equal
  rfl

private lemma map_fold_placed {small large : Nat}
    (source : QuantumLayout small) (target : QuantumLayout large)
    (position : Fin small ↪ Fin large)
    (dimensions : ∀ index,
      (source.wire index).dimension = (target.wire (position index)).dimension)
    (operators : List (UnitaryOperator source.register)) :
    UnitaryCircuit.operatorAt source target position dimensions
        (operators.foldr (fun operation accumulated => accumulated * operation) 1) =
      (operators.map (UnitaryCircuit.operatorAt source target position dimensions)).foldr
        (fun operation accumulated => accumulated * operation) 1 := by
  induction operators with
  | nil => exact UnitaryCircuit.operatorAt_one source target position dimensions
  | cons operator operators ih =>
      simp only [List.foldr_cons, List.map_cons]
      rw [UnitaryCircuit.operatorAt_mul, ih]

/-- Physical placement maps the real target list and preserves the entire spectator operator. -/
lemma maskedProduct_operatorAt {small large width : Nat}
    (source : QuantumLayout small) (target : QuantumLayout large)
    (placement : Fin small ↪ Fin large)
    (dimensions : ∀ index,
      (source.wire index).dimension = (target.wire (placement index)).dimension)
    (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (position : Fin width → Fin small)
    (qubit : ∀ index, (source.wire (position index)).dimension = 2)
    (mask : Fin width → Bool) (environment : oracles.Interpretation) :
    UnitaryCircuit.operatorAt source target placement dimensions
        (maskedProduct source oracles operator position qubit mask environment) =
      maskedProduct target oracles operator (fun index => placement (position index))
        (fun index => (dimensions (position index)).symm.trans (qubit index)) mask environment := by
  rw [maskedProduct, map_fold_placed, List.map_ofFn]
  apply congrArg (fun operators : List (UnitaryOperator target.register) =>
    operators.foldr (fun operation accumulated => accumulated * operation) 1)
  apply congrArg List.ofFn
  funext index
  change UnitaryCircuit.operatorAt source target placement dimensions
    (if mask index then
      (singleQubitAt source oracles operator (position index) (qubit index)).matrix environment
      else 1) = _
  cases selected : mask index
  · simp only [Bool.false_eq_true, ite_false]
    exact UnitaryCircuit.operatorAt_one source target placement dimensions
  · simp only [ite_true]
    exact UnitaryCircuit.operatorAt_singleQubit source target placement dimensions
      oracles operator (position index) (qubit index) environment

/-- A genuine physical inclusion retains the same complete masked operator. -/
lemma maskedProduct_embedding {small large width : Nat}
    {source : QuantumLayout small} {target : QuantumLayout large}
    (placement : QuantumLayout.Embedding source target)
    (oracles : OracleModel) (operator : UnitaryOperator (Qubits 1))
    (position : Fin width → Fin small)
    (qubit : ∀ index, (source.wire (position index)).dimension = 2)
    (mask : Fin width → Bool) (environment : oracles.Interpretation) :
    placement.liftOperator (maskedProduct source oracles operator position qubit mask environment) =
      maskedProduct target oracles operator (fun index => placement.position (position index))
        (fun index => (congrArg QuantumWire.dimension
          (placement.wire_eq (position index))).trans (qubit index)) mask environment := by
  rw [UnitaryCircuit.embedding_lift_eq_operatorAt]
  exact maskedProduct_operatorAt source target placement.position _
    oracles operator position qubit mask environment

end

end QuantumAlg.Gate
