/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Primitives.MAU.Multiplication.Gidney.Endpoint.Execution
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Endpoint.Execution
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Prepared.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Prepared.Placement
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Resources

/-! # Stored syntax of the actual prepared two-word unit multiplier -/

namespace QuantumAlg.MAU.Multiplication.Gidney

/-- Count the sequence and preparation, both actual placements and the complete gate list. -/
lemma prepared_size (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : (ZMod modulus.val)ˣ) :
    (preparedCode width modulus coefficient).size ≤ 2 * eventBound width + 6 := by
  change 1 + 1 + (1 + (preparedUnitary width modulus coefficient).size) ≤ _
  rw [preparedUnitary, Execution.unitaryOfEqualWires_size, placedMultiplier,
    UnitaryCircuit.unitaryCircuit_placeAt_size, program,
    EncodedBit.GateSpec.gateSpec_programList_size]
  have count := gidneyUnitMultiplicationGates_length_bound width modulus coefficient
  omega

/-- The native word allowance includes preparation and both actual placement nodes. -/
public def codeSizeLimit (width : Nat) : Nat := 2 * eventBound width + 6

/-- The same actual multiplier word with its prepared auxiliary cell satisfies the allowance. -/
public lemma algorithm_codeSize_le (width : Nat) (modulus : Fin (2 ^ width + 1))
    (coefficient : (ZMod modulus.val)ˣ) :
    (algorithm width modulus coefficient).run.code.size ≤ codeSizeLimit width := by
  exact prepared_size width modulus coefficient

end QuantumAlg.MAU.Multiplication.Gidney
