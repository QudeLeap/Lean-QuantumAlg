/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset

/-!
# Paid reuse of the declared EH quantum bank

A later sample resets the same live physical bank, then executes one
selected group-query member, physical exponent measurements and paid
packing in the same model. No new quantum bank is allocated.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

/-- Pay for reset before one more complete declared member and result write. -/
def reuse (parameter : CInputRef base (ParameterShape N)) :
    Circuit (model N) (Native.context base noQuantum N)
      (Native.context base noQuantum N) :=
  .seq (resetBank base noQuantum N)
    (body base noQuantum N parameter)

/-- Read the overwritten packed exponent result while retaining every cell and wire. -/
def reuseRun (parameter : CInputRef base (ParameterShape N)) :
    AlgorithmRun (model N) (Native.context base noQuantum N)
      (Native.context base noQuantum N) (.bits (measurementBits N)) where
  code := reuse base noQuantum N parameter
  output := Output.all (Native.context base noQuantum N)
    (.read (.storage (Native.resultRef base noQuantum N).toCStorageRef))

/-- Reuse preserves the complete original live manifest. -/
lemma reuse_output_listing (parameter : CInputRef base (ParameterShape N)) :
    (reuseRun base noQuantum N parameter).output.listing =
      (Native.context base noQuantum N).keys := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
