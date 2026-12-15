/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Prepared.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.ClassicalPool

/-! # Paid classical event coordinates of the real Prepared execution -/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared

noncomputable section

open Execution Execution.Instrument ClassicalRoutines.Modular
open ClassicalRoutines.NumberTheory.Checked
open ClassicalRoutines.NumberTheory.Checked.SignedReduction
open ClassicalRoutines.NumberTheory.XGCD.Native
open MAU.Addition.Gidney.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {Data : Type} {encoding : BinaryLabelEncoding Data}
  {width : Nat}

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model services

/-- Positive width retains the actual inverse and both native arithmetic passes. -/
def preparedClassicalBudget : Nat → ResourcePool
    (Model (oracles := oracles) (services := services))
  | 0 => 0
  | width + 1 => Native.Shared.checkedInverseEnvelope Model (width + 1) +
      Clean.cleanClassicalBudget (width + 1)

private lemma prepared_positive_classicalLedger_le
    (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((positiveProgram layout physical sameWires coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
      preparedClassicalBudget (width + 1) := by
  dsimp only
  intro original outcome
  rw [positive_trace, Reduction.classicalLedger_append]
  have first := Native.Shared.withCheckedInverse_pool_le
    (model := Model (oracles := oracles) (services := services))
    (under modulus (width + 1)) (under coefficient (width + 1))
    (statusCell ctx (width + 1)) (inverseCell ctx (width + 1))
    (produced coefficient modulus environment original).2
  have last := Clean.clean_positive_classicalLedger_le (ctx := preparedCtx ctx (width + 1))
    layout physical (prepared_wires physical sameWires) (under coefficient (width + 1))
    (Native.decisionRead (inverseCell ctx (width + 1))) (under modulus (width + 1))
    environment (produced coefficient modulus environment original).1 outcome.2
  exact add_le_add (Reduction.classicalLedger_le_pool _ _ first) last

/-- The exact dispatcher pays the actual two MACs and positive-capacity negative preparation. -/
lemma prepared_actual_classicalLedger_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, Reduction.classicalLedger
      ((program physical sameWires layout coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤
          preparedClassicalBudget width := by
  cases width with
  | zero => intros; exact le_rfl
  | succ width =>
      exact prepared_positive_classicalLedger_le layout physical sameWires coefficient modulus
        environment

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Prepared
