/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Size
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Batch.Recovery.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Batch.Recovery.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Batch.Reuse.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Batch.Reuse.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Size.Complete
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Finite.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Selection.Tail
import all QuantumAlg.Components.Classical.FirstAccepted.Direct.Optional.Allocation.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Model
import Lean.Elab.Tactic.Omega

/-! # Independent static size of the original complete finite retry circuit -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeFiniteRetry

open Execution ShortDLP.CompiledMAU
open ClassicalRoutines.FirstAccepted.Direct

noncomputable section

private def recoveryLimit (N : Nat) : Nat :=
  LatticeFixedBatchRecoveryMachine.originalRecoverySizeLimit N 14

private def firstLimit (N : Nat) : Nat := NativeBatch.codeSizeLimit N + recoveryLimit N + 3

private def reuseLimit (N : Nat) : Nat := NativeBatchReuse.codeSizeLimit N + recoveryLimit N + 3

private def suffixLimit (N count : Nat) : Nat := 1 + count * (1 + reuseLimit N)

/-- The finite syntax charges every first/reused batch and all original selection arms. -/
def codeSizeLimit (N : Nat) : Nat → Nat
  | 0 => 1
  | count + 1 => firstLimit N + suffixLimit N count + 10 * (count + 1) + 10

private lemma first_size_eq (base : RuntimeCtx .quantum)
    (noQuantum : base.quantumWires = []) {N : Nat} (input : Input N) :
    (NativeBatchRecovery.code base noQuantum input).size =
      1 + (NativeBatch.code base noQuantum N).size +
        (1 + 1 + (NativeBatchRecovery.body base noQuantum input).size) := rfl

private lemma first_size_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N : Nat} (input : Input N) :
    (NativeBatchRecovery.code base noQuantum input).size ≤ firstLimit N := by
  have sampling := NativeBatch.code_size_le base noQuantum N
  have recovery : (NativeBatchRecovery.body base noQuantum input).size ≤ recoveryLimit N :=
    LatticeFixedBatchRecoveryMachine.originalInto_size_le (model := RuntimeRound.model) input
      (NativeBatchRecovery.sourceParameter base noQuantum N)
      (NativeBatchRecovery.terminals base noQuantum N)
      (NativeBatchRecovery.resultRef base noQuantum N)
  rw [first_size_eq]
  unfold firstLimit
  omega

private lemma reuse_size_eq {N : Nat} (input : Input N) (base : RuntimeCtx .quantum)
    (sameWires : base.quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)
    (cells : Fin (measurementBits N) → CWriteRef base (.finite 2)) :
    (NativeBatchReuseRecovery.code base sameWires cells input).size =
      1 + (NativeBatchReuse.code base N sameWires cells).size +
        (1 + 1 + (NativeBatchReuseRecovery.body base input).size) := rfl

private lemma reuse_size_le {N : Nat} (input : Input N) (base : RuntimeCtx .quantum)
    (sameWires : base.quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)
    (cells : Fin (measurementBits N) → CWriteRef base (.finite 2)) :
    (NativeBatchReuseRecovery.code base sameWires cells input).size ≤ reuseLimit N := by
  have sampling := NativeBatchReuse.code_size_le base N sameWires cells
  have recovery : (NativeBatchReuseRecovery.body base input).size ≤ recoveryLimit N :=
    LatticeFixedBatchRecoveryMachine.originalInto_size_le (model := RuntimeRound.model) input
      (NativeBatchReuseRecovery.sourceParameter base N) (NativeBatchReuseRecovery.terminals base N)
      (NativeBatchReuseRecovery.resultRef base N)
  rw [reuse_size_eq]
  unfold reuseLimit
  omega

private lemma suffix_succ_size_eq {N : Nat} (input : Input N) (start : RuntimeCtx .quantum)
    (wires : start.quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)
    (cells : Fin (measurementBits N) → CWriteRef start (.finite 2)) (count : Nat) :
    (NativeRetryChain.suffixCode input start wires cells (count + 1)).size =
      1 + (NativeBatchReuseRecovery.code start wires cells input).size +
        (NativeRetryChain.suffixCode input (NativeBatchReuseRecovery.context start N)
          ((NativeBatchReuseRecovery.context_base_wires start N).trans wires)
          (fun index => NativeRetryChain.reuseWrite N (cells index)) count).size := rfl

private lemma suffix_size_le {N : Nat} (input : Input N) (start : RuntimeCtx .quantum)
    (wires : start.quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)
    (cells : Fin (measurementBits N) → CWriteRef start (.finite 2)) (count : Nat) :
    (NativeRetryChain.suffixCode input start wires cells count).size ≤ suffixLimit N count := by
  induction count generalizing start with
  | zero =>
      have empty : (NativeRetryChain.suffixCode input start wires cells 0).size = 1 := rfl
      simpa only [empty, suffixLimit, Nat.zero_mul, Nat.add_zero] using (Nat.le_refl 1)
  | succ count ih =>
      have member := reuse_size_le input start wires cells
      have suffix := ih (NativeBatchReuseRecovery.context start N)
        ((NativeBatchReuseRecovery.context_base_wires start N).trans wires)
        (fun index => NativeRetryChain.reuseWrite N (cells index))
      rw [suffix_succ_size_eq]
      simp only [suffixLimit, Nat.add_mul, Nat.one_mul] at suffix ⊢
      omega

private lemma selection_size {source : RuntimeCtx .quantum} {N length : Nat}
    (inputs : Fin length → CInputRef source (LatticeBatchRecoveryOutput.OutputShape N)) :
    (NativeRetrySelection.tail inputs).size = 10 * length + 8 := by
  have syntaxSize : (NativeRetrySelection.tail inputs).size =
      1 + 1 + (NativeRetrySelection.body inputs).size := rfl
  rw [syntaxSize, NativeRetrySelection.body, Optional.Allocation.into_size]
  omega

private lemma chain_size_eq (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N : Nat} (input : Input N) (count : Nat) :
    (NativeRetryChain.code base noQuantum input count).size =
      1 + (NativeBatchRecovery.code base noQuantum input).size +
        (NativeRetryChain.suffixCode input (NativeBatchRecovery.context base noQuantum N)
          (NativeRetryChain.firstWires base noQuantum N)
          (NativeRetryChain.firstCells base noQuantum N) count).size := rfl

private lemma positive_size_eq (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N : Nat} (input : Input N) (count : Nat) :
    (code base noQuantum input (count + 1)).size =
      1 + (NativeRetryChain.code base noQuantum input count).size +
        (NativeRetrySelection.tail (NativeRetryChain.resultRefs base noQuantum N count)).size := rfl

/-- The original finite run fits a syntax bound determined independently of its caller and Store. -/
lemma run_size_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
    {N : Nat} (input : Input N) (count : Nat) :
    (run base noQuantum input count).code.size ≤ codeSizeLimit N count := by
  rw [run_code]
  cases count with
  | zero => exact le_rfl
  | succ count =>
      have first := first_size_le base noQuantum input
      have suffix := suffix_size_le input (NativeBatchRecovery.context base noQuantum N)
        (NativeRetryChain.firstWires base noQuantum N)
        (NativeRetryChain.firstCells base noQuantum N) count
      rw [positive_size_eq, chain_size_eq, selection_size, codeSizeLimit]
      omega

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.NativeFiniteRetry
