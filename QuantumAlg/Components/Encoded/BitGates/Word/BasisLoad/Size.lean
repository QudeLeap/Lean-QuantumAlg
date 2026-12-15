/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.Word.BasisLoad
import all QuantumAlg.Components.Encoded.BitGates.Word.ConstantXor
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size

/-! # Static size of the actual literal fixed-word loader -/

namespace QuantumAlg.EncodedBit.Word.BasisLoad

/-- The stored list contains a serial node and native X for each selected bit. -/
lemma program_size_le {width : Nat} (physical : QubitLayout width) (oracles : OracleModel)
    (constant : Fin (2 ^ width)) : (program physical oracles constant).size ≤ 2 * width + 1 := by
  have bounded : (gates constant).length ≤ width := by
    rw [gates, xorConstantGates_length]
    exact constantOneIndices_length_le constant
  exact GateSpec.gateSpec_programList_size_le physical oracles _ width bounded

end QuantumAlg.EncodedBit.Word.BasisLoad
