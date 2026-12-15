/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.OriginalLabel
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Scope

/-! # Original declared selected-stage interface with actual paid operands -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- The public modulus fixes the syntax while every existing parameter reference remains valid. -/
def compatibleSelected (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (parameter : CInputRef base (ParameterShape N)) :
    Circuit (model N) (Native.context base noQuantum N) (Native.context base noQuantum N) :=
  let wires := Native.nativeOracle_context_wires base noQuantum N
  if 1 < N then
    normalizedStage
      (wires.symm.trans (Native.context base noQuantum N).quantumLayout_wires.symm)
      (Native.liftInput base noQuantum N parameter)
  else
    .unitary (Native.declaredMember N wires (Native.zeroParameter N))

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
