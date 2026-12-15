/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Core.Execution.Input.Successor.Distribution
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Observation

/-!
# Local latch admission from the actual bank initializer

Every positive record of the initialized local input has an absent latch.
The proof reads the original initialized bank and the actual successor store.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- The genuine initializer supplies absence in every positive local successor record. -/
lemma Initialized.nextInput_latch_absent (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) (N : Nat)
    {environment : (executionModel N).Environment} {Reference : Register}
    (original : OracleInput (executionModel N).classicalOracles base Reference)
    (record : Store (Initialized.bank base noQuantum N) × (executionModel N).HiddenState)
    (positive : 0 < (((Initialized.ready base noQuantum N).nextInput
      environment original).localState.block record).mass) :
    NativeFactorScan.latchValue (Initialized.cells base noQuantum N) record.1 = .optionNone := by
  let code := Initialized.ready base noQuantum N
  let entered := original.state.mapClassical (fun entry => (entry.1, (entry.2, ())))
  obtain ⟨actualRecord, sameStore, _sameService, present⟩ :=
    Circuit.nextInput_local_supported_execution
      (environment := environment) code original record positive
  have absent : NativeFactorScan.latchValue (Initialized.cells base noQuantum N)
      actualRecord.1 = .optionNone := by
    apply ExecutionState.supported_of_reference_zero (code.execute environment Reference entered)
      (fun entry => NativeFactorScan.latchValue (Initialized.cells base noQuantum N)
        entry.1 = .optionNone) _ actualRecord present
    intro left right
    refine (Initialized.ready_latch_reference (environment := environment) base noQuantum N entered
      (fun value => if value = .optionNone then (0 : ℂ) else 1) left right).trans ?_
    simp only [ite_true, ExecutionState.referenceFiberSum, zero_mul, Finset.sum_const_zero]
  simpa only [sameStore] using absent

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
