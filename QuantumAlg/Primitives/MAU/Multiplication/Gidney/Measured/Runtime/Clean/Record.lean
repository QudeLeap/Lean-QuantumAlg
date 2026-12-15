/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Program
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.Execution

/-!
# Complete chronological clean-multiplication instrument

The three actual stages compose their returned stores, hidden service states,
original histories and outcomes. The native exchange has one actual unitary
record and leaves all classical storage unchanged.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean

noncomputable section

open Execution Execution.Instrument EncodedBit ClassicalRoutines.Modular
open QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

/-- The actual unitary swap retains the complete original store, hidden state and history. -/
def swapActual (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : Instrument (swap layout physical sameWires) Unit environment where
  record store _ := (store, ())
  operator _ _ := (native physical sameWires layout.swapWordGates).matrix environment.quantum
  blocks := by
    intro Reference History _ state result
    rcases result with ⟨store, hidden, history, path⟩
    cases path
    refine (Circuit.execute_unitary_block_matrix (quantumEnvironment := environment)
      state (native physical sameWires layout.swapWordGates) store hidden history).trans ?_
    simp only [Fintype.sum_unique, ← Scope.lift_unitary]
    symm
    rw [Finset.sum_eq_single (store, (hidden, history))]
    · simp only [Instrument.retainedRecord]
      exact ite_eq_left trivial
    · intro original _ different
      simp only [Instrument.retainedRecord]
      refine ite_eq_right ?_
      intro same
      exact different (congrArg (fun value : Store ctx ×
        (services.HiddenState × (History × Unit)) =>
          (value.1, (value.2.1, value.2.2.1))) same)
    · intro absent
      exact (absent (Finset.mem_univ _)).elim

/-- Chronological actual outcomes compose without replacing either measured instrument. -/
def positiveActual (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) : RecordedInstrument.Packed
        (positiveProgram layout physical sameWires coefficient inverse modulus) environment := by
  let first := MAC.actual (width := width + 1) physical sameWires environment layout
      coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment layout
      inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  exact (first.2.2.seq ((swapActual layout physical sameWires environment).recorded.seq
    last.2.2)).pack

/-- All actual outcomes preserve chronological records, including the genuine empty-capacity
case. -/
def actual (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    {width : Nat} → (layout : MAC.Frame encoding width) →
      (coefficient inverse : CInputRef ctx (.unsignedWord width)) →
      (modulus : CInputRef ctx (.unsignedWord (width + 1))) →
        RecordedInstrument.Packed
          (program physical sameWires layout coefficient inverse modulus) environment
  | 0, _, _, _, _ => (Capacity.identityInstrument environment).recorded.pack
  | _width + 1, layout, coefficient, inverse, modulus =>
      positiveActual layout physical sameWires coefficient inverse modulus environment

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean
