/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Program


/-! # The fixed native reset of the original declared EH bank -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

/-- Reset the original live bank with the actual per-wire classical scratch scope. -/
def resetBank : Circuit (model N) (Native.context base noQuantum N)
    (Native.context base noQuantum N) :=
  ZReset.BankParallel.code
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)) BitWord.model


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
