/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Program
import all QuantumAlg.Core.Execution.Measurement.Sequence
import all QuantumAlg.Core.Algorithm.AlgorithmRun

/-!
# One actual original-width short-DLP observation

The public modulus and dimensions fix the original bank and measurements.
The stored parameter is normalized by paid classical operations when the
modulus is nontrivial. Its original first coordinate at a zero-width modulus
selects a single fixed unitary. The live bank, finite measurement cells and
paid bit packing survive in the complete output.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- The original parameter selects its complete stage using paid native arithmetic. -/
def selected (parameter : CInputRef base (ParameterShape N)) :
    Circuit (model N) (Native.context base noQuantum N)
      (Native.context base noQuantum N) :=
  StoredOperands.compatibleSelected base noQuantum N parameter

/-- The selected quantum stage, actual measurements and paid packing. -/
def body (parameter : CInputRef base (ParameterShape N)) :
    Circuit (model N) (Native.context base noQuantum N)
      (Native.context base noQuantum N) :=
  .seq (selected base noQuantum N parameter)
    (.seq (Circuit.measurementSequence (readouts base noQuantum N))
      (.classical (BitWord.application (packing base noQuantum N))))

/-- One prepared observation, with every actual operation in execution order. -/
def code (parameter : CInputRef base (ParameterShape N)) :
    Circuit (model N) base (Native.context base noQuantum N) :=
  .seq (prepare base noQuantum N)
    (.seq (allocate base noQuantum N) (body base noQuantum N parameter))

/-- Return the packed exponent bits while retaining every live bank and cell. -/
def run (parameter : CInputRef base (ParameterShape N)) :
    AlgorithmRun (model N) base (Native.context base noQuantum N)
      (.bits (measurementBits N)) where
  code := code base noQuantum N parameter
  output := Output.all (Native.context base noQuantum N)
    (.read (.storage (Native.resultRef base noQuantum N).toCStorageRef))

/-- The output enumerates every live storage entry. -/
lemma output_listing (parameter : CInputRef base (ParameterShape N)) :
    (run base noQuantum N parameter).output.listing =
      (Native.context base noQuantum N).keys := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
