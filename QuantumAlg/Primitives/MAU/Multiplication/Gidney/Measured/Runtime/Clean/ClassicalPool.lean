/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Negative.ClassicalPool

/-! # Paid classical event coordinates of the real Clean execution -/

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

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- Both actual MACs pay their width-indexed coordinates; the swap is quantum-only. -/
def cleanClassicalBudget (width : Nat) : ResourcePool
    (Model (oracles := oracles) (services := services)) :=
  width • Row.rowClassicalBudget width + Negative.negativeClassicalBudget width

lemma clean_positive_classicalLedger_le (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1)) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((positiveProgram layout physical sameWires coefficient inverse modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      cleanClassicalBudget (width + 1) := by
  dsimp only
  intro original outcome
  let first := MAC.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment
    (measuredFrame layout) inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  let swapped := swapPath (oracles := oracles) (services := services) layout physical sameWires
  have swapLedger := Reduction.classicalLedger_zero _
    (clean_swap_classical (oracles := oracles) (services := services)
      layout physical sameWires swapped)
  rw [positive_record_trace layout physical sameWires coefficient inverse modulus environment,
    Reduction.classicalLedger_append, Reduction.classicalLedger_append,
    swapLedger, zero_add]
  have firstBound := MAC.mac_actual_classicalLedger_le (width := width + 1) physical sameWires
    (measuredFrame layout) coefficient modulus environment original outcome.1
  have lastBound := Negative.negative_actual_classicalLedger_le (width := width + 1) physical
    sameWires (measuredFrame layout) inverse modulus environment original outcome.2.2
  exact add_le_add firstBound lastBound

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean
