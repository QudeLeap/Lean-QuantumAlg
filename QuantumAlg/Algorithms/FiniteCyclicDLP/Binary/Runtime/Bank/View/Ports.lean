/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Bank.View
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Samples
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Components.Gates.ClassicalMask.OwnedTarget.Operator
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum

/-! # The physical split preserves the original order of all exponent positions -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace Gate.ClassicalMask

noncomputable section

variable (geometry : Geometry) {ctx : RuntimeCtx .quantum}
    (before after : List (RuntimeEntry .quantum)) (key : StorageKey)
    (entry : ctx.entries = before ++ .ownedLayout key geometry.layout :: after)

local notation "opened" => openExponentView geometry ctx before after key entry
local notation "viewed" => ExponentView.viewed opened

private def originalTarget : OwnedTarget ctx (geometry.phaseWidth + geometry.phaseWidth) :=
  let bank : OwnedBank ctx :=
    ⟨before, after, key, geometry.qubitCount, geometry.layout, entry⟩
  bank.target ⟨Fin.castAdd geometry.orderWidth, Fin.castAdd_injective _ _⟩
    (fun _ => geometryQubit geometry _)

private lemma viewedWires : ctx.quantumLayout.wires = (viewed).quantumLayout.wires :=
  quantumLayout_wires_of_quantumWires (opened).view.quantumWires_eq

/-- All phase wires retain the original chronological order in the viewed caller. -/
def viewPhasePorts : Fin (geometry.phaseWidth + geometry.phaseWidth) ↪
    Fin (viewed).systemCount :=
  let target := originalTarget geometry before after key entry
  let original : Fin (geometry.phaseWidth + geometry.phaseWidth) ↪ Fin ctx.systemCount :=
    ⟨target.contextPosition, target.ownedTarget_contextPosition_injective⟩
  original.trans (positionsOfEqualWires ctx.quantumLayout (viewed).quantumLayout
    (viewedWires geometry before after key entry)).toEmbedding

lemma viewPhasePorts_wire (index : Fin (geometry.phaseWidth + geometry.phaseWidth)) :
    ((viewed).quantumLayout.wire (viewPhasePorts geometry before after key entry index)) =
      geometry.layout.wire (Fin.castAdd geometry.orderWidth index) := by
  let target := originalTarget geometry before after key entry
  exact (wireAtCorrespondingPosition ctx.quantumLayout (viewed).quantumLayout
    (viewedWires geometry before after key entry) (target.contextPosition index)).trans
      (target.ownedTarget_contextPosition_wire index)

lemma viewPhasePorts_left_wire (index : Fin geometry.phaseWidth) :
    ((viewed).quantumLayout.wire
      (viewPhasePorts geometry before after key entry (Fin.castAdd geometry.phaseWidth index))) =
      (firstLayout geometry).wire index := by
  rw [viewPhasePorts_wire]
  simp only [Geometry.layout, QuantumLayout.append, Fin.append_left, ← exponentPair geometry]

lemma viewPhasePorts_right_wire (index : Fin geometry.phaseWidth) :
    ((viewed).quantumLayout.wire
      (viewPhasePorts geometry before after key entry (Fin.natAdd geometry.phaseWidth index))) =
      (secondLayout geometry).wire index := by
  rw [viewPhasePorts_wire]
  simp only [Geometry.layout, QuantumLayout.append, Fin.append_left, ← exponentPair geometry,
    Fin.append_right]

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
