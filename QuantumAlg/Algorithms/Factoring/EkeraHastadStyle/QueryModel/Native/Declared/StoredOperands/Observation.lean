/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset

/-!
# Actual original-width observations from borrowed storage

The borrowed modulus and retained sampled parameter enter the same fixed
paid stage. The first observation uses the original zero-prepared bank.
A later observation uses the original fixed reset of that same bank.
Both retain the original readout cells and packed terminal output.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N))

private lemma bankWires :
    (layout N).wires = (Native.context base noQuantum N).quantumLayout.wires :=
  (Native.nativeOracle_context_wires base noQuantum N).symm.trans
    (Native.context base noQuantum N).quantumLayout_wires.symm

/-- The actual runtime modulus and parameter feed the original placed stage. -/
def sampleStage : Circuit (model N) (Native.context base noQuantum N)
    (Native.context base noQuantum N) :=
  scopedStage (bankWires base noQuantum N) (Native.liftInput base noQuantum N modulus)
    (Native.liftInput base noQuantum N parameter)

/-- The actual stage, original terminal measurements, and paid packing. -/
def sampleBody : Circuit (model N) (Native.context base noQuantum N)
    (Native.context base noQuantum N) :=
  .seq (sampleStage base noQuantum N modulus parameter)
    (.seq (Circuit.measurementSequence (readouts base noQuantum N))
      (.classical (BitWord.application (packing base noQuantum N))))

/-- The first paid observation uses the actual original bank preparation. -/
def firstCode : Circuit (model N) base (Native.context base noQuantum N) :=
  .seq (prepare base noQuantum N)
    (.seq (allocate base noQuantum N) (sampleBody base noQuantum N modulus parameter))

/-- Later observations reset and reuse the actual original bank, cells and packing. -/
def reusedCode : Circuit (model N) (Native.context base noQuantum N)
    (Native.context base noQuantum N) :=
  .seq (resetBank base noQuantum N) (sampleBody base noQuantum N modulus parameter)

/-- Both observations read the original packed terminal and list every surviving caller key. -/
def observationOutput :
    Output (Native.context base noQuantum N) (.bits (measurementBits N)) :=
  Output.all (Native.context base noQuantum N)
    (.read (.storage (Native.resultRef base noQuantum N).toCStorageRef))

/-- The actual initial borrowed-modulus observation. -/
def firstRun :
    AlgorithmRun (model N) base (Native.context base noQuantum N) (.bits (measurementBits N)) :=
  ⟨firstCode base noQuantum N modulus parameter, observationOutput base noQuantum N⟩

/-- The actual reused borrowed-modulus observation on the same unchanged bank. -/
def reusedRun :
    AlgorithmRun (model N) (Native.context base noQuantum N) (Native.context base noQuantum N)
      (.bits (measurementBits N)) :=
  ⟨reusedCode base noQuantum N modulus parameter, observationOutput base noQuantum N⟩

/-- The scratch cells are all released and every original storage entry survives. -/
lemma firstRun_output_listing :
    (firstRun base noQuantum N modulus parameter).output.listing =
      (Native.context base noQuantum N).keys := rfl

/-- Reused observation exposes exactly the same complete original storage list. -/
lemma reusedRun_output_listing :
    (reusedRun base noQuantum N modulus parameter).output.listing =
      (Native.context base noQuantum N).keys := rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
