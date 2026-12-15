/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Pair.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.ThreeBit.First

/-! # The actual three-bit test shares the legacy pair's seven-wire physical blocks -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution UnitaryCircuit

noncomputable section

private def fixturePorts (side : Fin 2) : Fin 7 ↪ Fin (fixtureContext side).systemCount :=
  (finCongr (by fin_cases side <;> rfl)).toEmbedding

private def fixtureOverall : Fin 14 ↪ Fin fixtureCaller.systemCount :=
  (finCongr (by rfl)).toEmbedding

private lemma fixture_port_dims (side : Fin 2) (port : Fin 7) :
    ((fixtureContext side).quantumLayout.wire (fixturePorts side port)).dimension = 2 := by
  fin_cases side <;> fin_cases port <;> rfl

private lemma fixture_caller_dims (port : Fin 14) :
    (fixtureCaller.quantumLayout.wire (fixtureOverall port)).dimension = 2 := by
  fin_cases port <;> rfl

private lemma fixture_logical (side : Fin 2) (bit : Fin 4) :
    (threeBitBank side).position bit =
      fixturePorts side (WireAddress.littleEndianWire (bit.castLE (by decide))) := by
  let target := littleEndianOwnedTarget (width := 3) (fixtureOwned side) (by change 4 ≤ 7; decide)
    (fun _ => rfl)
  change target.contextPosition bit = _
  apply target.ownedTarget_contextPosition_unique bit
  fin_cases side <;> fin_cases bit <;> rfl

private def fixtureSourcePorts :
    ConsecutiveBankPorts (ambient := 7) fixturePlacement (by decide) where
  overall := fixtureOverall
  firstPorts := fixturePorts 0
  secondPorts := fixturePorts 1
  overallDims := fixture_caller_dims
  firstDims := fixture_port_dims 0
  secondDims := fixture_port_dims 1
  originalLeft := by
    intro port
    apply fixtureCaller.quantumLayout.position_eq_of_identity_eq
    rw [fixturePlacement.embedding.contextEmbedding_position_wire,
      (ContextEmbedding.alongUnion (fixtureContext 0) (fixtureContext 1)
        fixtureApart).contextEmbedding_position_wire]
    fin_cases port <;> rfl
  originalRight := by
    intro port
    apply fixtureCaller.quantumLayout.position_eq_of_identity_eq
    rw [fixturePlacement.embedding.contextEmbedding_position_wire,
      (ContextEmbedding.alongUnionRight (fixtureContext 0) (fixtureContext 1)
        fixtureApart).contextEmbedding_position_wire]
    fin_cases port <;> rfl
  firstLogical := fixture_logical 0
  secondLogical := fixture_logical 1

/-- Both live orders follow the exact legacy pair at the original physical addresses. -/
lemma threeBitPair_source (oracles : OracleModel) (environment : oracles.Interpretation)
    {N : Nat} (positive : 0 < N) (small : N < 16) :
    let expansion := OrderExpansion.canonical N positive
    let padded := Native.padHigh (target := 7)
      ((intrinsic_within_capacity (width := 3) positive small).trans (by decide))
      (Intrinsic.circuit oracles expansion)
    twoBankPreparationOperator (oracles := oracles) fixturePlacement fixtureBorrowed
      (threeBitBank 0).record ((threeBitBank 0).operator environment)
      ((threeBitBank 1).operator environment) (fixtureStore N) =
        operatorAt (binaryLayout 14) fixtureCaller.quantumLayout fixtureOverall
          (fun i => (fixture_caller_dims i).symm)
          ((ConcreteCircuitAccess.pairConsecutiveCircuit padded).matrix environment) := by
  apply twoBankPreparation_eq_paddedWords (fits := by decide) fixturePlacement positive small
    fixtureSourcePorts (fixtureInputLayout 0) (fixtureInputLayout 1) (fixturePrefixLayout 0)
    (fixturePrefixLayout 1) fixtureBorrowed (fixtureStore N) _ (by decide) (by decide) environment
  rw [fixtureOrder, Nat.mod_eq_of_lt small]

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
