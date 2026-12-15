/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Batch.Layout

/-! # Actual word packing into each fixed sixteen-sample cell -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

/-- The second actual pack of measured exponent cells into one sample slot. -/
def copyOp (index : Fin 16) :
    ClassicalOp (.fixedVector (measurementBits N) (.finite 2))
      (.bits (measurementBits N)) (context base noQuantum N)
        (context base noQuantum N) :=
  .packFiniteBits (measurementBits N)
    (context base noQuantum N)
    (.fixedVector fun position =>
      .storage (Native.cells (storageContext base N)
        (storage_empty base noQuantum N) N position).toCStorageRef)
    (terminalRef base noQuantum N index)

/-- Pay for that pack in the declared classical operation model. -/
def copy (index : Fin 16) :
    Circuit (model N) (context base noQuantum N) (context base noQuantum N) :=
  BitWord.instruction (execution := model N) (copyOp base noQuantum N index)


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Batch
