/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.Hadamard.Layer
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Components.Gates.Hadamard.Layer
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Base.UnitaryCircuit.Tensor
import all QuantumAlg.Core.Base.UnitaryCircuit.Layout

/-!
# Complete stored syntax of a parallel Hadamard layer

Each actual native instruction and every parallel constructor contributes.
The empty layer retains its identity node, while equality transport changes
only the dependent layout type and introduces no stored syntax.
-/

namespace QuantumAlg.Gate.HadamardLayer

noncomputable section

private lemma cast_size {gates : GateModel} {oracles : OracleModel} {count : Nat}
    {left right : QuantumLayout count} (same : left = right)
    (program : UnitaryCircuit gates oracles left) :
    (program.castLayout same).size = program.size := by
  cases same
  rfl

/-- The actual complete parallel tree has a width-only exact static size. -/
public lemma circuit_size (oracles : OracleModel) (width : Nat) :
    (circuit oracles width).size = 2 * width + 1 := by
  induction width with
  | zero => rfl
  | succ width ih =>
      rw [circuit, cast_size]
      change 1 + (circuit oracles width).size + 1 = 2 * (width + 1) + 1
      rw [ih]
      omega

end

end QuantumAlg.Gate.HadamardLayer
