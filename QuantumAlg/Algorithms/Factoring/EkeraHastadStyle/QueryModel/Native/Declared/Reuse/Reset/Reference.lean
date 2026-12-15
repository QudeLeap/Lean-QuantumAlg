/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Observation
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Reference.Observation


/-! # The actual physical reset preserves the caller and establishes the original bank seed -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

variable {environment : (model N).Environment}

/-- Actual paid reset establishes the same physical seed for every input block. -/
lemma reset_seeded {Reference : Register} {History : Type} [Fintype History]
    (state : State (Native.context base noQuantum N) Reference
      ((model N).HiddenState × History)) :
    BasisSeeded.Holds (Native.context base noQuantum N).quantumLayout.zeroLabel
      ((resetBank base noQuantum N).execute environment Reference state) := by
  exact ZReset.BankParallel.seeded (environment := environment) (services := .empty)
    (operations := BitWord.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)) state

/-- The scratch-scoped reset preserves every store-weighted reference entry. -/
lemma reset_reference {Reference : Register} {History : Type} [Fintype History]
    (state : State (Native.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (weight : Store (Native.context base noQuantum N) → ℂ)
    (leftRef rightRef : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((resetBank base noQuantum N).execute environment Reference state)
      (fun entry _ => weight entry.1) leftRef rightRef =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight entry.1) leftRef rightRef := by
  exact ZReset.BankParallel.referenceFiberSum_preserved (environment := environment)
    (services := .empty) (operations := BitWord.model)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)) state weight leftRef rightRef


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
