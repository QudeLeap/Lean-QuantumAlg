/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Tail
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Program
import all QuantumAlg.Core.Execution.Retained.Run

/-!
# Actual first-success selection after every requested batch

The actual batch chain runs first. Retained allocation then creates the one
selected-result cell, and the proved optional allocator consumes the original
chronological factor references. The execution record retains every source
block, original caller history and both real circuit paths.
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

/-- The original complete batch chain precedes selection of its actual chronological factors. -/
def code (input : Input N) (count : Nat) :
    Circuit RuntimeRound.model base (context (NativeRetryChain.context base noQuantum N count) N) :=
  .seq (NativeRetryChain.code base noQuantum input count)
    (tail (NativeRetryChain.resultRefs base noQuantum N count))

/-- Output reads the selected physical cell and manifests every surviving live entry. -/
def run (input : Input N) (count : Nat) :
    AlgorithmRun RuntimeRound.model base
      (context (NativeRetryChain.context base noQuantum N count) N)
      (LatticeBatchRecoveryOutput.OutputShape N) where
  code := code base noQuantum input count
  output := Output.all (context (NativeRetryChain.context base noQuantum N count) N)
    (.read (.storage (resultRef (NativeRetryChain.context base noQuantum N count) N).toCStorageRef))

/-- Every old live entry and the new selected cell occurs in the complete output manifest. -/
lemma output_listing (input : Input N) (count : Nat) :
    (run base noQuantum input count).output.listing =
      (context (NativeRetryChain.context base noQuantum N count) N).keys := rfl

/-- The real tail appends its path while preserving the original chain record and caller history. -/
def selectionRecord (input : Input N) (count : Nat)
    (record : (NativeRetryChain.run base noQuantum input count).Record) :
    (run base noQuantum input count).Record :=
  let selected := step (environment := environment)
    (NativeRetryChain.resultRefs base noQuantum N count)
    (record.1, record.2.1)
  (selected.1.1, (selected.1.2, (record.2.2.1, (record.2.2.2, selected.2))))

/-- The same original chain execution feeds the complete actual selection tail. -/
lemma code_execute (input : Input N) (count : Nat) :
    Circuit.RetainedTailRecord (environment := environment)
      (NativeRetryChain.code base noQuantum input count)
      (tail (NativeRetryChain.resultRefs base noQuantum N count))
      (step (environment := environment) (NativeRetryChain.resultRefs base noQuantum N count)) :=
  Circuit.RetainedRecord.after (environment := environment) _ _ _ (tail_execute _)

/-- The actual complete run maps the chain record through the actual retained-tail record. -/
lemma run_execute (input : Input N) (count : Nat) :
    AlgorithmRun.RetainedRecord (environment := environment)
      (NativeRetryChain.run base noQuantum input count)
      (run base noQuantum input count) (selectionRecord (environment := environment)
        base noQuantum input count) := by
  unfold selectionRecord run code
  exact AlgorithmRun.RetainedRecord.ofTail (environment := environment)
    (NativeRetryChain.run base noQuantum input count)
    (tail (NativeRetryChain.resultRefs base noQuantum N count))
    (Output.all (context (NativeRetryChain.context base noQuantum N count) N)
      (.read (.storage
        (resultRef (NativeRetryChain.context base noQuantum N count) N).toCStorageRef)))
    (step (environment := environment)
      (NativeRetryChain.resultRefs base noQuantum N count)) (tail_execute _)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeRetrySelection
