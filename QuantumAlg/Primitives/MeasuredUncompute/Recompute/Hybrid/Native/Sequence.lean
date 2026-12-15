/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native

/-! # Actual records of two sequential native instructions on the same bank. -/

namespace QuantumAlg.MeasuredUncompute.Recompute.Hybrid
open Execution EncodedBit
noncomputable section

lemma native_pair_hasRecord {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum}
    (first second : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (environment : (StoredBits.model services).Environment) :
    MeasuredUncompute.Recompute.Hybrid.HasRecord
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) first).seq
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
          (allowAllocation := false) second))
      (Circuit.sequenceStoreRecord
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) first)
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) second)
        (MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
          (allowAllocation := false) first)
        (MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
          (allowAllocation := false) second))
      (fun _ => second.matrix environment.quantum * first.matrix environment.quantum)
      environment :=
  MeasuredUncompute.Recompute.Hybrid.HasRecord.seq
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) first)
        (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false) second)
    (MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
          (allowAllocation := false) first)
    (MeasuredUncompute.Recompute.Hybrid.nativeRecord (services := services)
          (allowAllocation := false) second)
    (fun _ => first.matrix environment.quantum) (fun _ => second.matrix environment.quantum)
    environment (MeasuredUncompute.Recompute.Hybrid.native_hasRecord first environment)
    (MeasuredUncompute.Recompute.Hybrid.native_hasRecord second environment)

end
end QuantumAlg.MeasuredUncompute.Recompute.Hybrid
