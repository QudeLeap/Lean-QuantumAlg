/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Source

/-! # Original endpoint padding introduces no new system action or address change -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

private lemma canonicalPlacement_identity (width : Nat)
    (operator : UnitaryOperator (binaryLayout width).register) :
    operatorAt (binaryLayout width) (binaryLayout width) (Function.Embedding.refl _)
      (fun _ => rfl) operator = operator := by
  apply Subtype.ext
  funext row column
  rw [operatorAt_entry_of_surjective _ _ _ _ (fun index => ⟨index, rfl⟩)]
  rfl

variable {ctx : RuntimeCtx .quantum} {width ambient N : Nat} {oracles : OracleModel}
    (bank : Bank ctx width) (positive : 0 < N) (fits : N < 2 ^ (width + 1))
    (geometry : width + 1 ≤ ambient)

local notation "expansion" => OrderExpansion.canonical N positive

variable (ports : Fin ambient ↪ Fin ctx.systemCount)
    (dimensions : ∀ i, ((binaryLayout ambient).wire i).dimension =
      (ctx.quantumLayout.wire (ports i)).dimension)
    (physicalAddress : ∀ index : Fin (width + 1),
      bank.position index = ports (WireAddress.littleEndianWire (index.castLE geometry)))
    (environment : oracles.Interpretation) (store : Store ctx)

private lemma intrinsic_within_capacity (positive : 0 < N) (fits : N < 2 ^ (width + 1)) :
    Intrinsic.width (OrderExpansion.canonical N positive) ≤ width + 1 := by
  let bits := OrderExpansion.canonical N positive
  let last : Fin bits.count := ⟨bits.count - 1, by
    have nonempty := bits.count_pos
    omega⟩
  exact Nat.succ_le_iff.mpr (canonicalEll_below_capacity positive fits last)

include dimensions physicalAddress in
/-- At the full caller width, the paid bank equals the original padded source operator. -/
lemma Bank.operator_eq_padded
    (layout : bank.InputLayout) (prefixLayout : bank.PrefixLayout)
    (actual : (store.read (readWord bank.order)).toNat = N) :
    let within := (intrinsic_within_capacity positive fits).trans geometry
    bank.operator environment store =
      operatorAt (binaryLayout ambient) ctx.quantumLayout ports dimensions
        ((Native.padHigh within (Intrinsic.circuit oracles expansion)).matrix environment) := by
  let within := (intrinsic_within_capacity positive fits).trans geometry
  let source := Intrinsic.circuit oracles expansion
  let padding := paddedPorts within (Function.Embedding.refl _)
  have mapped :
      (Native.padHigh within source).matrix environment =
        operatorAt (sourceLayout positive) (binaryLayout ambient) padding (fun _ => rfl)
          (source.matrix environment) :=
    padHigh_matrix_operatorAt within (Function.Embedding.refl _) source _
      environment (canonicalPlacement_identity _ _).symm
  have sameAddress (slot : Fin (width + 1))
      (old : Fin (Intrinsic.width expansion)) (same : slot.val = old.val) :
      bank.position slot = (padding.trans ports) (WireAddress.littleEndianWire old) := by
    have shifted : WireAddress.littleEndianWire (slot.castLE geometry) =
        padding (WireAddress.littleEndianWire old) := by
      apply Fin.ext
      change ambient - 1 - slot.val =
        ambient - Intrinsic.width expansion + (WireAddress.littleEndianWire old).val
      rw [paddedLittleEndian_value within old, same]
    exact (physicalAddress slot).trans (congrArg ports shifted)
  dsimp only
  rw [mapped, operatorAt_compose]
  exact bank.operator_eq_source positive fits (padding.trans ports) _ sameAddress
    environment store layout prefixLayout actual

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
