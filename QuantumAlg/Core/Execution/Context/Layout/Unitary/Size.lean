/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Context.Layout.Unitary
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Base.UnitaryCircuit.Size

/-!
# Structural size of equal-wire placement

Placing a native word on the same physical wires contributes one embedding node.
-/

namespace QuantumAlg.Execution

/-- Equal-wire placement retains the word and adds its actual embedding node. -/
public lemma unitaryOfEqualWires_size {gates : GateModel} {oracles : OracleModel}
    {leftCount rightCount : Nat} (left : QuantumLayout leftCount)
    (right : QuantumLayout rightCount) (sameWires : left.wires = right.wires)
    (program : UnitaryCircuit gates oracles left) :
    (unitaryOfEqualWires left right sameWires program).size = 1 + program.size := by
  rfl

end QuantumAlg.Execution
