/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Size
public import QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec
import all QuantumAlg.Components.QubitPrimitive
import Lean.Elab.Tactic.Omega

/-!
# Static syntax size of the actual encoded native gate list

The list constructor adds one sequence and one native leaf per source entry,
and retains its final identity. The event-cardinality relation below belongs
to this specific construction; it is not a bound for arbitrary circuits.
-/

namespace QuantumAlg.EncodedBit.GateSpec

variable {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Each source entry stores one native leaf and its sequence node. -/
lemma gateSpec_programList_size (layout : QubitLayout encoding.width)
    (oracles : OracleModel) (gates : List (GateSpec encoding)) :
    (programList layout oracles gates).size = 2 * gates.length + 1 := by
  induction gates with
  | nil => rfl
  | cons gate rest induction =>
      change 1 + 1 + (programList layout oracles rest).size = _
      rw [induction]
      simp only [List.length_cons]
      omega

/-- The size/event-cardinality relation holds for this literal native list. -/
lemma gateSpec_programList_size_eventCard (layout : QubitLayout encoding.width)
    (oracles : OracleModel) (gates : List (GateSpec encoding)) :
    (programList layout oracles gates).size =
      2 * (programList layout oracles gates).eventCost.card + 1 := by
  rw [gateSpec_programList_size, programList_eventCost_card]

/-- An independently proved list-length ceiling gives a static syntax ceiling. -/
lemma gateSpec_programList_size_le (layout : QubitLayout encoding.width)
    (oracles : OracleModel) (gates : List (GateSpec encoding))
    (bound : Nat) (bounded : gates.length ≤ bound) :
    (programList layout oracles gates).size ≤ 2 * bound + 1 := by
  rw [gateSpec_programList_size]
  omega

end QuantumAlg.EncodedBit.GateSpec
