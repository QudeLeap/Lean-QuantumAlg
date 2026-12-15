/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Completion
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Iteration
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Program
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Reset
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Size.Selected
import all QuantumAlg.Algorithms.Factoring.ShorStyle.FactorRecovery.Size.Declared
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Sampler.Retained.Size
import all QuantumAlg.Core.Execution.Measurement.Size
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Size

/-! # Independent full syntax allowance for the original declared Shor round -/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime

open Execution FactorRecovery

noncomputable section

private lemma allocate_size (ctx : RuntimeCtx .quantum) (N : Nat) :
    (allocate ctx N).size = 2 * phaseBits N + 3 := by
  have stored := MeasurementCells.allocate_size (model := executionModel N)
    (Storage.resultContext ctx N) 2 (phaseBits N)
  rw [allocate, Circuit.circuit_seq_size, Circuit.circuit_retain_size]
  calc
    _ = 1 + 1 + (2 * phaseBits N + 1) := congrArg (fun size => 1 + 1 + size) stored
    _ = _ := by omega

private lemma readouts_size (ctx : RuntimeCtx .quantum) (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires) :
    (Circuit.measurementSequence (gates := AlgorithmGate.model)
      (oracles := DeclaredSource.model (modulusBits N) (phaseBits N)) (operations := BitWord.model)
      (classicalOracles := .empty) (allowAllocation := true) (readouts ctx N sameWires)).size =
      2 * phaseBits N + 1 := by
  rw [Circuit.measurementSequence_size, readouts, List.length_ofFn]

private lemma selected_size_le (ctx : RuntimeCtx .quantum) (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N))) :
    (selected ctx N sameWires parameter).size ≤
      CapacityQuery.fixedQuerySize (modulusBits N) :=
  CapacityQuery.fixedQuery_size_le
    (CapacityQuery.originalBankWires ((Storage.quantumWires ctx N).trans sameWires))
    (.first (Storage.liftInput ctx N parameter))

private lemma query_code_size_le (ctx : RuntimeCtx .quantum) (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires)
    (parameter : CInputRef ctx (ParameterShape (modulusBits N))) :
    (Runtime.code ctx N sameWires parameter).size ≤
      CapacityQuery.fixedQuerySize (modulusBits N) + 4 * phaseBits N + 8 := by
  have query := selected_size_le ctx N sameWires parameter
  simp only [Runtime.code, body, Circuit.circuit_seq_size, allocate_size, readouts_size,
    Circuit.circuit_classical_size]
  omega

private lemma iteration_size_le (ctx : RuntimeCtx .quantum) (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires) :
    (Iteration.code ctx N sameWires).size ≤
      CapacityQuery.fixedQuerySize (modulusBits N) + 4 * phaseBits N +
        Sampler.Retained.codeSizeLimit (modulusBits N) + 9 := by
  have drawn : (Sampler.Retained.circuit (model := executionModel N) ctx N).size =
      Sampler.Retained.codeSizeLimit (modulusBits N) :=
    Sampler.Retained.run_codeSize (model := executionModel N) ctx N
  have query := query_code_size_le (Iteration.sampledContext ctx N) N
    ((Iteration.sampled_quantumWires ctx N).trans sameWires)
    (.storage (Sampler.Retained.parameterRef ctx N).toCStorageRef)
  rw [Iteration.code, Circuit.circuit_seq_size, drawn]
  omega

private lemma reset_size_le (ctx : RuntimeCtx .quantum) (N : Nat)
    (sameWires : ctx.quantumWires = (layout N).wires) :
    (reset ctx N sameWires).size ≤ 9 * bankQubits N + 5 := by
  rw [reset, ZReset.BankParallel.code_size, reset_bank_systemCount ctx N sameWires]
  split <;> omega

/-- Static size allowance for one original chronological round, including its full reset. -/
def declaredRoundSize (N : Nat) : Nat :=
  CapacityQuery.fixedQuerySize (modulusBits N) + 4 * phaseBits N +
    Sampler.Retained.codeSizeLimit (modulusBits N) +
      declaredVisitSize N + 9 * bankQubits N + 16

/-- Independent round allowance for every actual shape and original modulus input. -/
lemma Completion.code_size_le (ctx : RuntimeCtx .quantum) (N : Nat) (input : Input N)
    (sameWires : ctx.quantumWires = (layout N).wires)
    (cells : NativeFactorScan.Cells ctx N)
    (result : CWriteRef ctx (.option (.unsignedWord (modulusBits N)))) :
    (Completion.code ctx N input sameWires cells result).size ≤ declaredRoundSize N := by
  have sampled := iteration_size_le ctx N sameWires
  have recovery : (Completion.feedback ctx N input cells result).size ≤ declaredVisitSize N :=
    declaredVisit_size_le (model := executionModel N) input (Completion.inputs ctx N)
      (Completion.cells ctx N cells) (Completion.liftWrite ctx N result)
  have zeroed := reset_size_le (Iteration.context ctx N) N
    ((Iteration.quantumWires ctx N).trans sameWires)
  rw [Completion.code, Circuit.circuit_seq_size, Circuit.circuit_seq_size, declaredRoundSize]
  omega

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime
