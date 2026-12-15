/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.PairPorts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local.Operands
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Pair.Source
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Padded
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Native
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Intrinsic
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Concrete.Circuit.Exponents

/-! # Exact source operator on the actual scoped two-bank preparation -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime UnitaryCircuit

noncomputable section

private def paidSourceWord (geometry : Geometry) {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth) :
    UnitaryCircuit AlgorithmGate.model geometry.oracleModel geometry.exponentLayout :=
  ConcreteCircuitAccess.pairConsecutiveCircuit
    (OrderPreparation.Native.padHigh ((intrinsic_within_capacity positive within).trans fits)
      (OrderPreparation.Intrinsic.circuit geometry.oracleModel (OrderExpansion.canonical N
        positive)))

private def phaseSourceOperator (geometry : Geometry) {viewed : RuntimeCtx .quantum}
    (physical : Fin (geometry.phaseWidth + geometry.phaseWidth) ↪ Fin viewed.systemCount)
    (dims : ∀ port, (viewed.quantumLayout.wire (physical port)).dimension = 2)
    {N : Nat} (positive : 0 < N) (within : N < 2 ^ (geometry.orderWidth + 1))
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (environment : geometry.oracleModel.Interpretation) : UnitaryOperator viewed.register :=
  operatorAt geometry.exponentLayout viewed.quantumLayout physical
    (fun port => (dims port).symm)
    ((paidSourceWord geometry positive within fits).matrix environment)

variable {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (opened : ExponentView geometry ctx)
    (leftCells rightCells : Cells opened.viewed (bankWorkShapes geometry.orderWidth))
    (leftDistinct : leftCells.Distinct) (rightDistinct : rightCells.Distinct)
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (firstQubits : ∀ port : Fin opened.first.count, (opened.first.layout.wire port).dimension = 2)
    (secondQubits : ∀ port : Fin opened.second.count,
      (opened.second.layout.wire port).dimension = 2)
    (apart : List.Disjoint (bankLocalContext opened.first leftCells leftDistinct).keys
      (bankLocalContext opened.second rightCells rightDistinct).keys)

/-- The native record's actual owned port order gives both the original source operators. -/
lemma phasePair_operator_eq {N : Nat} (positive : 0 < N)
    (within : N < 2 ^ (geometry.orderWidth + 1))
    (physical : Fin (geometry.phaseWidth + geometry.phaseWidth) ↪ Fin opened.viewed.systemCount)
    (dims : ∀ port, (opened.viewed.quantumLayout.wire (physical port)).dimension = 2)
    (firstWire : ∀ port, opened.viewed.quantumLayout.wire
      (physical (Fin.castAdd geometry.phaseWidth port)) =
      opened.first.layout.wire (port.cast opened.firstWidth.symm))
    (secondWire : ∀ port, opened.viewed.quantumLayout.wire
      (physical (Fin.natAdd geometry.phaseWidth port)) =
      opened.second.layout.wire (port.cast opened.secondWidth.symm))
    (borrowed : CInputRef opened.viewed (.unsignedWord (geometry.orderWidth + 1)))
    (store : Store opened.viewed) (liveOrder : (store.read borrowed).toNat = N)
    (leftFresh : ∀ member ∈ leftCells.keys, member ∉ borrowed.storageKeys)
    (cellKeys : List.Disjoint leftCells.keys rightCells.keys)
    (environment : geometry.oracleModel.Interpretation) :
    let placed := placePhaseBanks opened leftCells rightCells leftDistinct
      rightDistinct fits firstQubits secondQubits apart
    let left := phaseFirstBank opened leftCells leftDistinct fits firstQubits
    let right := phaseSecondBank opened rightCells rightDistinct fits secondQubits
    twoBankPreparationOperator (oracles := geometry.oracleModel) placed borrowed left.record
      (left.operator environment) (right.operator environment) store =
        phaseSourceOperator geometry physical dims positive within fits environment := by
  let placed := placePhaseBanks opened leftCells rightCells leftDistinct
    rightDistinct fits firstQubits secondQubits apart
  let ports := consecutivePortsOfView opened leftCells rightCells leftDistinct rightDistinct fits
    firstQubits secondQubits apart physical dims firstWire secondWire
  have firstKey : placed.leftOrder.key ∈ leftCells.keys :=
    bankInLocalContext_order_key opened.first leftCells leftDistinct
      (phaseFirstFits opened fits) firstQubits
  have secondKey : placed.rightOrder.key ∈ rightCells.keys :=
    bankInLocalContext_order_key opened.second rightCells rightDistinct
      (phaseSecondFits opened fits) secondQubits
  have separateCopies : placed.rightOrder.key ∉ (readWord placed.leftOrder).storageKeys := by
    simp only [readWord, CInputRef.storageKeys, List.mem_singleton]
    intro same
    exact List.disjoint_left.mp cellKeys firstKey (same ▸ secondKey)
  exact twoBankPreparation_eq_paddedWords (oracles := geometry.oracleModel)
    placed fits positive within ports
    (bankInLocalContext_inputLayout opened.first leftCells leftDistinct
      (phaseFirstFits opened fits) firstQubits)
    (bankInLocalContext_inputLayout opened.second rightCells rightDistinct
      (phaseSecondFits opened fits) secondQubits)
    (bankInLocalContext_prefixLayout opened.first leftCells leftDistinct
      (phaseFirstFits opened fits) firstQubits)
    (bankInLocalContext_prefixLayout opened.second rightCells rightDistinct
      (phaseSecondFits opened fits) secondQubits)
    borrowed store liveOrder (leftFresh _ firstKey) separateCopies environment

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
