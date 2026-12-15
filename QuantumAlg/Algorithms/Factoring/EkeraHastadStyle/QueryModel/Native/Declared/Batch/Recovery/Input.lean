/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Pairs

/-! # The stored parameter and terminal inputs shared by actual EH recovery -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

/-- The original sampled parameter remains in its actual retained cell. -/
def parameter : CInputRef (Batch.context base noQuantum N) (ParameterShape N) :=
  .storage (Batch.parameterRef base noQuantum N).toCStorageRef

/-- The recovery reads all sixteen actual terminal cells in sampling order. -/
def terminals : LatticePairRecoveryBatch.Terminals (Batch.context base noQuantum N) N :=
  fun index => .storage (Batch.terminalRef base noQuantum N index).toCStorageRef


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch.Recovery
