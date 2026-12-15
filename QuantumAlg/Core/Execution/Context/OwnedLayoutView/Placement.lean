/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Placement

/-! # An owned layout scope preserves the actual ordered physical ports -/

namespace QuantumAlg.OwnedLayoutView

noncomputable section

/-- The same position after restoring the original owned grouping. -/
def sourcePosition {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (port : Fin viewed.systemCount) :
    Fin original.systemCount :=
  port.cast (congrArg List.length view.quantumWires_eq.symm)

private lemma wireList_get_of_eq (first second : List QuantumWire) (equal : first = second)
    (port : Fin second.length) :
    first.get (port.cast (congrArg List.length equal.symm)) = second.get port := by
  cases equal
  rfl

/-- The restored position exists on the identical physical wire record. -/
lemma sourcePosition_wire {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (port : Fin viewed.systemCount) :
    original.quantumLayout.wire (view.sourcePosition port) = viewed.quantumLayout.wire port :=
  wireList_get_of_eq original.quantumWires viewed.quantumWires view.quantumWires_eq port

private lemma lift_wireList_operatorAt {count : Nat} (source : QuantumLayout count)
    (first second : List QuantumWire)
    (firstDistinct : (first.map QuantumWire.identity).Nodup)
    (secondDistinct : (second.map QuantumWire.identity).Nodup) (same : first = second)
    (ports : Fin count ↪ Fin second.length) (originalPorts : Fin count ↪ Fin first.length)
    (dimensions : ∀ i, (source.wire i).dimension = (second.get (ports i)).dimension)
    (originalDimensions : ∀ i, (source.wire i).dimension = (first.get (originalPorts i)).dimension)
    (samePorts : ∀ i, (ports i).val = (originalPorts i).val)
    (operator : UnitaryOperator source.register) :
    UnitaryOperator.reindex
        (Equiv.cast (congrArg Register.Index (congrArg wireListRegister same))).symm
        (UnitaryCircuit.operatorAt source (QuantumLayout.ofWires second secondDistinct) ports
          dimensions operator) =
      UnitaryCircuit.operatorAt source (QuantumLayout.ofWires first firstDistinct)
        originalPorts originalDimensions operator := by
  cases same
  have sameEmbedding : ports = originalPorts :=
    Function.Embedding.ext fun i => Fin.ext (samePorts i)
  subst originalPorts
  apply Subtype.ext
  rfl

/-- Restoring the owned frame leaves every selected port and every spectator unchanged. -/
lemma liftUnitary_operatorAt {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) {count : Nat} (source : QuantumLayout count)
    (ports : Fin count ↪ Fin viewed.systemCount)
    (originalPorts : Fin count ↪ Fin original.systemCount)
    (dimensions : ∀ i, (source.wire i).dimension =
      (viewed.quantumLayout.wire (ports i)).dimension)
    (originalDimensions : ∀ i, (source.wire i).dimension =
      (original.quantumLayout.wire (originalPorts i)).dimension)
    (samePorts : ∀ i, view.sourcePosition (ports i) = originalPorts i)
    (operator : UnitaryOperator source.register) :
    view.liftUnitary
        (UnitaryCircuit.operatorAt source viewed.quantumLayout ports dimensions operator) =
      UnitaryCircuit.operatorAt source original.quantumLayout originalPorts
        originalDimensions operator :=
  lift_wireList_operatorAt source original.quantumWires viewed.quantumWires
    original.identitiesNodup viewed.identitiesNodup view.quantumWires_eq ports originalPorts
    dimensions originalDimensions (fun i => congrArg Fin.val (samePorts i)) operator

end

end QuantumAlg.OwnedLayoutView
