/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Base.UnitaryCircuit.Binary.Width
public import QuantumAlg.Core.Base.UnitaryCircuit.Size
import all QuantumAlg.Core.Base.UnitaryCircuit.Binary.Width
import all QuantumAlg.Core.Base.UnitaryCircuit.Size

/-! # Static size under equality of canonical qubit widths -/

namespace QuantumAlg.UnitaryCircuit
noncomputable section

/-- Rewriting the width expression preserves the complete stored native tree. -/
public lemma castQubitWidth_size {gates : GateModel} {oracles : OracleModel}
    {source target : Nat} (same : source = target)
    (body : UnitaryCircuit gates oracles
      (QuantumSignature.qubits source).canonicalPlacement.layout) :
    (body.castQubitWidth same).size = body.size := by
  subst target
  rfl

end
end QuantumAlg.UnitaryCircuit
