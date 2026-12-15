/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Parameters.Source
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.Layout
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.Sampling.Batch.Reuse.ProductDispatch.Repetition.Size
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Size
import all QuantumAlg.Components.Encoded.BitGates.GateSpec.Size
import all QuantumAlg.Core.Execution.Circuit.Size.Composition
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Bank
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Model
import Lean.Elab.Tactic.Omega

/-! # Independent static size of the first and reused actual Ekerå–Håstad batches -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical

open Execution ShortDLP.CompiledMAU

noncomputable section

namespace NativeBatch

/-- Count the original sampler, its sole bank initialization, and all sixteen stored rounds. -/
def codeSizeLimit (N : Nat) : Nat :=
  ShorStyle.Canonical.Sampler.Retained.codeSizeLimit (modulusBits N) +
    2 * (reloadGates (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N).length +
    2 * measurementBits N + 9 +
    NativeBatchReuse.ProductDispatch.Repetition.codeFromSizeLimit N 16

private lemma bank_prepare_size (ctx : RuntimeCtx .quantum) (noQuantum : ctx.quantumWires = [])
    (m ell width N : Nat) :
    (RuntimeBank.prepare (operations := BitWord.model) (services := .empty)
      ctx noQuantum m ell width N).size = 2 * (reloadGates m ell width N).length + 5 := by
  have syntaxSize : (RuntimeBank.prepare (operations := BitWord.model) (services := .empty)
      ctx noQuantum m ell width N).size =
        1 + 1 + (1 + (RuntimeBank.loadProgram ctx noQuantum m ell width N).size) := rfl
  have loadSize : (RuntimeBank.loadProgram ctx noQuantum m ell width N).size =
      1 + (reloadProgram m ell width N).size :=
    unitaryOfEqualWires_size (runtimeLayout m ell width)
      (RuntimeBank.context ctx noQuantum m ell width).quantumLayout
      (RuntimeBank.shortDLP_runtimeBank_layoutWires ctx noQuantum m ell width)
      (reloadProgram m ell width N)
  rw [syntaxSize, loadSize, reloadProgram, EncodedBit.GateSpec.gateSpec_programList_size]
  omega

/-- The first actual batch includes its complete native sampling and owned-bank syntax. -/
lemma code_size_le (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat) :
    (code base noQuantum N).size ≤ codeSizeLimit N := by
  have sample :
      (ShorStyle.Canonical.Sampler.Retained.circuit (model := RuntimeRound.model) base N).size =
        ShorStyle.Canonical.Sampler.Retained.codeSizeLimit (modulusBits N) :=
    ShorStyle.Canonical.Sampler.Retained.run_codeSize (model := RuntimeRound.model) base N
  have repeated : (rounds base noQuantum N).size ≤
      NativeBatchReuse.ProductDispatch.Repetition.codeFromSizeLimit N 16 :=
    NativeBatchReuse.ProductDispatch.Repetition.codeFrom_size_le N (readyContext base noQuantum N)
      (nativeBatch_ready_wires base noQuantum N) (parameter base noQuantum N)
      (cells base noQuantum N) 16
  let prepare := RuntimeBank.prepare (operations := BitWord.model) (services := .empty)
    (sampledContext base N) (nativeBatch_sampled_noQuantum base noQuantum N)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N
  let allocate := MeasurementCells.allocate (model := RuntimeRound.model)
    (bankContext base noQuantum N) 2 (measurementBits N)
  have prepared : prepare.size =
      2 * (reloadGates (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N).length + 5 :=
    bank_prepare_size (sampledContext base N) (nativeBatch_sampled_noQuantum base noQuantum N)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N) N
  have allocated : allocate.size = 2 * measurementBits N + 1 :=
    MeasurementCells.allocate_size (model := RuntimeRound.model)
      (bankContext base noQuantum N) 2 (measurementBits N)
  have syntaxSize : (code base noQuantum N).size =
      1 + (1 + (1 +
        (ShorStyle.Canonical.Sampler.Retained.circuit (model := RuntimeRound.model) base N).size +
          prepare.size) + allocate.size) + (rounds base noQuantum N).size := rfl
  rw [syntaxSize, sample, prepared, allocated]
  unfold codeSizeLimit
  omega

end NativeBatch

namespace NativeBatchReuse

/-- Reuse retains the same sampler and all sixteen rounds on the already live bank. -/
def codeSizeLimit (N : Nat) : Nat :=
  1 + ShorStyle.Canonical.Sampler.Retained.codeSizeLimit (modulusBits N) +
    ProductDispatch.Repetition.codeFromSizeLimit N 16

/-- Static size includes the real reused-bank code, including every stored alternative. -/
lemma code_size_le (base : RuntimeCtx .quantum) (N : Nat)
    (sameWires : base.quantumWires =
      (runtimeLayout (shortLogBits N) (tradeoffBits N) (arithmeticBits N)).wires)
    (originalCells : Fin (measurementBits N) → CWriteRef base (.finite 2)) :
    (code base N sameWires originalCells).size ≤ codeSizeLimit N := by
  have sample :
      (ShorStyle.Canonical.Sampler.Retained.circuit (model := RuntimeRound.model) base N).size =
        ShorStyle.Canonical.Sampler.Retained.codeSizeLimit (modulusBits N) :=
    ShorStyle.Canonical.Sampler.Retained.run_codeSize (model := RuntimeRound.model) base N
  have repeated : (ProductDispatch.Repetition.rounds N base sameWires originalCells).size ≤
      ProductDispatch.Repetition.codeFromSizeLimit N 16 :=
    ProductDispatch.Repetition.codeFrom_size_le N (ProductDispatch.sampled base N)
      (ProductDispatch.Repetition.sampledWires N base sameWires)
      (ProductDispatch.Repetition.sampledParameter N base)
      (ProductDispatch.Repetition.sampledCells N base originalCells) 16
  have syntaxSize : (code base N sameWires originalCells).size =
      1 + (ShorStyle.Canonical.Sampler.Retained.circuit (model := RuntimeRound.model) base N).size +
        (ProductDispatch.Repetition.rounds N base sameWires originalCells).size := rfl
  rw [syntaxSize, sample]
  exact Nat.add_le_add_left repeated _

end NativeBatchReuse

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical
