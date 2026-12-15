/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Mask.EmbeddedCnot
import all QuantumAlg.Core.Execution.Context.OwnedLayoutView.Unitary

/-! # Regrouping an owned bank retains its original ordered physical gate action -/

namespace QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel

open Execution

noncomputable section

private lemma same_wire_layout {count : Nat} (left right : QuantumLayout count)
    (same : left.wires = right.wires) : left = right := by
  apply same_layout
  funext index
  have values := congrArg (fun wires : List QuantumWire => wires[index.val]?) same
  have leftAt : left.wires[index.val]? = some (left.wire index) := by
    simp [QuantumLayout.wires, index.isLt]
  have rightAt : right.wires[index.val]? = some (right.wire index) := by
    simp [QuantumLayout.wires, index.isLt]
  rw [leftAt, rightAt] at values
  exact Option.some.inj values

private lemma equalWires_cast {small large : Nat}
    (left : QuantumLayout small) (right : QuantumLayout large)
    (same : left.wires = right.wires) (registers : left.register = right.register) :
    basisOfEqualWires left right same = Equiv.cast (congrArg Register.Index registers) := by
  have count : small = large := by
    simpa only [QuantumLayout.wires, List.length_ofFn] using congrArg List.length same
  subst large
  have layouts := same_wire_layout left right same
  subst right
  apply Equiv.ext
  intro basis
  change basisOfEqualWires left left rfl basis = basis
  funext index
  apply Fin.ext
  exact basisOfEqualWires_value left left rfl basis index

/-- The actual owned view lifts by the original equal-wire physical placement. -/
lemma ownedView_liftUnitary_eq_equalWires {original viewed : RuntimeCtx .quantum}
    (view : OwnedLayoutView original viewed) (oracles : OracleModel)
    (program : UnitaryCircuit AlgorithmGate.model oracles viewed.quantumLayout)
    (environment : oracles.Interpretation) :
    view.liftUnitary (program.matrix environment) =
      (unitaryOfEqualWires viewed.quantumLayout original.quantumLayout
        (viewed.quantumLayout_wires.trans (view.quantumWires_eq.symm.trans
          original.quantumLayout_wires.symm)) program).matrix environment := by
  rw [unitaryOfEqualWires_matrix,
    equalWires_cast _ _ _ view.register_eq.symm]
  rfl

end

end QuantumAlg.EncodedBit.WindowLookup.RuntimeTable.MaskParallel
