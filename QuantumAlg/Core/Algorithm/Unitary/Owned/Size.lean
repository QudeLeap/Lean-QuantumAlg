/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
public import QuantumAlg.Core.Execution.Circuit.Size
import all QuantumAlg.Core.Algorithm.Unitary.Endpoint
import all QuantumAlg.Core.Algorithm.Unitary.Owned
import all QuantumAlg.Core.Algorithm.Unitary.Owned.Binary
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size

/-! # Static size of the actual owned unitary execution wrapper -/

namespace QuantumAlg.UnitaryExecution.Owned

variable {gates : GateModel} {oracles : OracleModel} {width : Nat}

/-- The supplied word is stored beneath one physical placement and one execution node. -/
public lemma algorithm_codeSize {layout : QuantumLayout width}
    (word : UnitaryCircuit gates oracles layout) :
    (algorithm word).run.code.size = 2 + word.size := by
  have placed : (program word).size = 1 + word.size :=
    Execution.unitaryOfEqualWires_size layout (context layout).quantumLayout (sameWires layout) word
  change 1 + (program word).size = 2 + word.size
  omega

namespace Binary

/-- Canonical binary placement uses the same complete execution wrapper. -/
public lemma algorithm_codeSize (word : UnitaryCircuit gates oracles (layout width)) :
    (algorithm word).run.code.size = 2 + word.size :=
  Owned.algorithm_codeSize word

end Binary

end QuantumAlg.UnitaryExecution.Owned
