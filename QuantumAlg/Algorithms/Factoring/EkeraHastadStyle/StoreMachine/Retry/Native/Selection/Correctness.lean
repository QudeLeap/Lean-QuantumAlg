/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Seed
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Resources
import all QuantumAlg.Core.Execution.Borrowed.Preservation
import all QuantumAlg.Core.Execution.Retained.Distribution

/-!
# First-success values and complete actual execution maps

The mathematical result folds the original chronological optional values
from an empty seed. The proof relates it to the actual retained write while
preserving every original source read and arbitrary quantum-reference block.
Distribution equalities map the same actual chain, without an independent
sampling law or additional probabilistic assumption.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection

open Execution ShortDLP.CompiledMAU
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

variable {environment :
  (ExecutionModel.quantum AlgorithmGate.model .empty BitWord.model).Environment}

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {source : RuntimeCtx .quantum} {N length : Nat}

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

/-- The actual selected output is the structural first-success projection of the chain output. -/
lemma run_output (input : Input N) (count : Nat)
    (before : Store (NativeRetryChain.context base noQuantum N count))
    (hidden : RuntimeRound.model.HiddenState) :
    (run base noQuantum input count).output.eval
        (step (environment := environment)
          (NativeRetryChain.resultRefs base noQuantum N count) (before, hidden)).1.1 =
      firstValue ((NativeRetryChain.run base noQuantum input count).output.eval before) :=
  tail_output _ before hidden

/-- Selection preserves the actual chain's complete outgoing quantum-reference marginal. -/
lemma code_quantumMarginal (input : Input N) (count : Nat) :
    Circuit.RetainedTailQuantumPreserved (environment := environment)
      (NativeRetryChain.code base noQuantum input count)
      (tail (NativeRetryChain.resultRefs base noQuantum N count)) :=
  Circuit.RetainedTailRecord.quantumPreserved (environment := environment)
    _ _ _ (code_execute base noQuantum input count)

/-- The same actual chain and its selection tail restore the borrowed interface jointly. -/
lemma code_borrowedRestored (input : Input N) (count : Nat) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (RuntimeRound.model.HiddenState × History)) :
    (code base noQuantum input count).BorrowedRestored Reference state
      ((code base noQuantum input count).execute environment Reference state) := by
  unfold code
  apply Circuit.borrowedRestored_seq
  · exact NativeRetryChain.code_borrowedRestored base noQuantum input count Reference state
  · exact tail_borrowedRestored _ Reference _

/-- Actual complete record probabilities are the deterministic real selection-record map. -/
lemma executionDistribution (specification : Input N) (count : Nat)
    {Reference : Register}
    (input : OracleInput RuntimeRound.model.classicalOracles base Reference) :
    (run base noQuantum specification count).executionDistribution environment input =
      ((NativeRetryChain.run base noQuantum specification count).executionDistribution environment
        input).map
        (selectionRecord (environment := environment) base noQuantum specification count) :=
  AlgorithmRun.RetainedRecord.executionDistribution_eq_map (environment := environment)
    (NativeRetryChain.run base noQuantum specification count)
    (run base noQuantum specification count) (selectionRecord (environment := environment)
      base noQuantum specification count)
    (run_execute base noQuantum specification count) input

/-- The selected output law is the first-success map of the same actual chain output law. -/
lemma outputDistribution (specification : Input N) (count : Nat)
    {Reference : Register}
    (input : OracleInput RuntimeRound.model.classicalOracles base Reference) :
    (run base noQuantum specification count).outputDistribution environment input =
      ((NativeRetryChain.run base noQuantum specification count).outputDistribution environment
        input).map
        (firstValue (N := N)) := by
  have projected : (run base noQuantum specification count).result ∘
      selectionRecord (environment := environment) base noQuantum specification count =
      firstValue ∘ (NativeRetryChain.run base noQuantum specification count).result := by
    funext record
    exact run_output (environment := environment)
      base noQuantum specification count record.1 record.2.1
  unfold AlgorithmRun.outputDistribution
  rw [executionDistribution, PMF.map_comp, projected]
  exact (PMF.map_comp (NativeRetryChain.run base noQuantum specification count).result
    ((NativeRetryChain.run base noQuantum specification count).executionDistribution environment
      input)
    (firstValue (N := N))).symm

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection
