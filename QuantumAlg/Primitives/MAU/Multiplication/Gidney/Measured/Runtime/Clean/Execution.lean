/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Clean.Record

/-!
# Exact actual clean-multiplication blocks and operator composition

Full retained execution blocks preserve arbitrary original references and
histories. The composed operator uses the true chronological stage records.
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

/-- The exact positive-capacity block formula retains arbitrary reference and original history. -/
lemma clean_positive_blocks (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width
    + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ result, (((positiveProgram layout physical sameWires coefficient inverse modulus).execute
        environment
      Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
          if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
            referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
              (state.block original).matrix *
                (referenceLift Reference
                  (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
          else 0 := by
  dsimp only
  let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state

/-- The actual three-stage record restores the complete original classical and hidden state. -/
lemma clean_positive_state (layout : MAU.Multiplication.Gidney.Measured.Layout encoding (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  dsimp only
  intro original outcome
  let first := MAC.actual (width := width + 1) physical sameWires environment layout
      coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment layout
      inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  change (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2.2).1 = _
  exact (Negative.negative_actual_state (width := width + 1) physical sameWires layout inverse
    modulus environment _ outcome.2.2).trans
      (MAC.mac_actual_state (width := width + 1) physical sameWires layout coefficient modulus
        environment original outcome.1)

/-- The actual operator is the chronological product of the two measured MACs and native swap. -/
lemma clean_positive_operator (layout : MAU.Multiplication.Gidney.Measured.Layout encoding
    (width + 1))
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient inverse : CInputRef ctx (.unsignedWord (width + 1)))
    (modulus : CInputRef ctx (.unsignedWord (width + 2)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := positiveActual layout physical sameWires coefficient inverse modulus environment
    let first := MAC.actual (width := width + 1) physical sameWires environment layout
        coefficient modulus
    let last := Negative.actual (width := width + 1) physical sameWires environment layout
        inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    letI : Fintype first.1 := first.2.1
    letI : Fintype last.1 := last.2.1
    ∀ original outcome, chosen.2.2.operator original outcome =
      last.2.2.operator original outcome.2.2 *
        ((native physical sameWires layout.swapWordGates).matrix environment.quantum :
          HilbertOperator ctx.register) * first.2.2.operator original outcome.1 := by
  dsimp only
  intro original outcome
  let first := MAC.actual (width := width + 1) physical sameWires environment layout
      coefficient modulus
  let last := Negative.actual (width := width + 1) physical sameWires environment layout
      inverse modulus
  let : Fintype first.1 := first.2.1
  let : Fintype last.1 := last.2.1
  change (last.2.2.operator (first.2.2.record original outcome.1).1 outcome.2.2 * _) * _ = _
  have restored : (first.2.2.record original outcome.1).1 = original :=
    MAC.mac_actual_state (width := width + 1) physical sameWires layout coefficient modulus
      environment original outcome.1
  rw [restored]
  rfl

/-- The actual full-width dispatcher preserves the complete caller store and hidden state. -/
lemma clean_actual_state (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  cases width with
  | zero => intros; rfl
  | succ width =>
      exact clean_positive_state layout physical sameWires coefficient inverse modulus environment

/-- The actual dispatcher retains every original execution block, reference and history. -/
lemma clean_actual_blocks (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : MAC.Frame encoding width) (coefficient inverse : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := actual physical sameWires environment layout coefficient inverse modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ result, (((program physical sameWires layout coefficient inverse modulus).execute environment
      Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
          if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
            referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
              (state.block original).matrix *
                (referenceLift Reference
                  (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
          else 0 := by
  dsimp only
  let chosen := actual physical sameWires environment layout coefficient inverse modulus
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.Clean
