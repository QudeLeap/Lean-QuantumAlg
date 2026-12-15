/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Physical
import all QuantumAlg.Core.Execution.Trace
import all QuantumAlg.Core.Execution.Measurement.Cells.Bounds

/-! # Exact counts for the original live exponent measurement cells -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

private lemma readouts_events
    (path : (Circuit.measurementSequence (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model)
      (readouts base noQuantum N)).Path) :
    (Circuit.measurementSequence (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model)
      (readouts base noQuantum N)).eventTrace path =
      List.replicate (measurementBits N)
        (Circuit.zEvent (gates := AlgorithmGate.model)
          (oracles := ShortDLP.declaredModel N (Native.parameters N))
          (operations := BitWord.model) 2) := by
  rw [Circuit.measurementSequence_eventTrace, readouts, List.map_ofFn]
  simp only [Native.nativeOracle_context_qubits N
    (Native.nativeOracle_context_wires base noQuantum N)]
  exact List.ofFn_const _ _

private lemma readouts_depth (duration : Resource.Event (model N) → Nat)
    (path : (Circuit.measurementSequence (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).Path) :
    (Circuit.measurementSequence (allowAllocation := true) (gates := AlgorithmGate.model)
      (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).depth duration path =
        measurementBits N * duration (.measurement (2 : ℕ+)) := by
  rw [Circuit.measurementSequence_depth, readouts, List.map_ofFn]
  simp only [Native.nativeOracle_context_qubits N
    (Native.nativeOracle_context_wires base noQuantum N)]
  simp only [Function.comp_def, Circuit.zEvent, List.ofFn_const,
    List.sum_replicate, nsmul_eq_mul, Nat.cast_id]

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
