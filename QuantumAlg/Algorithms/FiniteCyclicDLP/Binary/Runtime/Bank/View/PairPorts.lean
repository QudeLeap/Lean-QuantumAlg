/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Ports
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.Local.Ports
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View.Placement
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Bank.Pair.Source

/-! # The actual paid bank children occupy the original consecutive exponent ports -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace OrderPreparation.Runtime UnitaryCircuit

noncomputable section

variable {geometry : Geometry} {ctx : RuntimeCtx .quantum}
    (opened : ExponentView geometry ctx)
    (leftCells rightCells : Cells opened.viewed (bankWorkShapes geometry.orderWidth))
    (leftDistinct : leftCells.Distinct) (rightDistinct : rightCells.Distinct)
    (fits : geometry.orderWidth + 1 ≤ geometry.phaseWidth)
    (firstQubits : ∀ port : Fin opened.first.count,
      (opened.first.layout.wire port).dimension = 2)
    (secondQubits : ∀ port : Fin opened.second.count,
      (opened.second.layout.wire port).dimension = 2)
    (apart : List.Disjoint (bankLocalContext opened.first leftCells leftDistinct).keys
      (bankLocalContext opened.second rightCells rightDistinct).keys)

private def firstLocalPorts :
    Fin geometry.phaseWidth ↪
      Fin (bankLocalContext opened.first leftCells leftDistinct).systemCount :=
  (finCongr opened.firstWidth.symm).toEmbedding.trans
    (bankLocalPorts opened.first leftCells leftDistinct)

private def secondLocalPorts :
    Fin geometry.phaseWidth ↪
      Fin (bankLocalContext opened.second rightCells rightDistinct).systemCount :=
  (finCongr opened.secondWidth.symm).toEmbedding.trans
    (bankLocalPorts opened.second rightCells rightDistinct)

local notation "firstLocal" => firstLocalPorts opened leftCells leftDistinct
local notation "secondLocal" => secondLocalPorts opened rightCells rightDistinct

/-- Pair placement preserves the given order of actual physical ports and the bank bit order. -/
def consecutivePortsOfView
    (physical : Fin (geometry.phaseWidth + geometry.phaseWidth) ↪ Fin opened.viewed.systemCount)
    (dims : ∀ port, (opened.viewed.quantumLayout.wire (physical port)).dimension = 2)
    (firstWire : ∀ port, opened.viewed.quantumLayout.wire
      (physical (Fin.castAdd geometry.phaseWidth port)) =
      opened.first.layout.wire (port.cast opened.firstWidth.symm))
    (secondWire : ∀ port, opened.viewed.quantumLayout.wire
      (physical (Fin.natAdd geometry.phaseWidth port)) =
      opened.second.layout.wire (port.cast opened.secondWidth.symm)) :
    let pair := placePhaseBanks opened leftCells rightCells leftDistinct rightDistinct fits
      firstQubits secondQubits apart
    ConsecutiveBankPorts (ambient := geometry.phaseWidth) pair fits := by
  let placement := placePhaseBanks opened leftCells rightCells leftDistinct rightDistinct fits
    firstQubits secondQubits apart
  change ConsecutiveBankPorts (ambient := geometry.phaseWidth) placement fits
  refine {
    overall := physical
    firstPorts := firstLocal
    secondPorts := secondLocal
    overallDims := dims
    firstDims := fun index => (congrArg QuantumWire.dimension
      (bankLocalPorts_wire opened.first leftCells leftDistinct
        (index.cast opened.firstWidth.symm))).trans (firstQubits _)
    secondDims := fun index => (congrArg QuantumWire.dimension
      (bankLocalPorts_wire opened.second rightCells rightDistinct
        (index.cast opened.secondWidth.symm))).trans (secondQubits _)
    originalLeft := by
      intro port
      apply opened.viewed.quantumLayout.position_eq_of_identity_eq
      rw [placement.embedding.contextEmbedding_position_wire,
        ContextEmbedding.contextEmbedding_position_wire]
      exact congrArg QuantumWire.identity
        ((bankLocalPorts_wire opened.first leftCells leftDistinct _).trans (firstWire port).symm)
    originalRight := by
      intro port
      apply opened.viewed.quantumLayout.position_eq_of_identity_eq
      rw [placement.embedding.contextEmbedding_position_wire,
        ContextEmbedding.contextEmbedding_position_wire]
      exact congrArg QuantumWire.identity
        ((bankLocalPorts_wire opened.second rightCells rightDistinct _).trans
          (secondWire port).symm)
    firstLogical := by
      intro bit
      refine (bankInLocalContext_ports opened.first leftCells leftDistinct
        (phaseFirstFits opened fits) firstQubits bit).trans ?_
      apply congrArg (bankLocalPorts opened.first leftCells leftDistinct)
      apply Fin.ext
      dsimp [WireAddress.littleEndianWire, WireAddress.bitIndex]
      rw [opened.firstWidth]
    secondLogical := by
      intro bit
      refine (bankInLocalContext_ports opened.second rightCells rightDistinct
        (phaseSecondFits opened fits) secondQubits bit).trans ?_
      apply congrArg (bankLocalPorts opened.second rightCells rightDistinct)
      apply Fin.ext
      dsimp [WireAddress.littleEndianWire, WireAddress.bitIndex]
      rw [opened.secondWidth]
  }

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
