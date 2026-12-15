/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Record

/-!
# Runtime MAC restoration and complete execution blocks

The prefix restores the whole original Store before the next real row reads
its operands. All retained paths, hidden service state, incoming History,
arbitrary Reference and subnormalized block weights remain explicit.
-/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC

noncomputable section

open Execution Execution.Instrument
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Each actual prefix restores both the entire caller Store and hidden service state. -/
lemma mac_prefix_actual_state (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (count : Nat) (bounded : count ≤ width) :
    let chosen := prefixActual layout physical sameWires coefficient modulus environment
      count bounded
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  induction count with
  | zero => intros; rfl
  | succ count ih =>
      dsimp only
      intro original outcome
      let first := prefixActual layout physical sameWires coefficient modulus environment
        count (by omega)
      let : Fintype first.1 := first.2.1
      let last := Row.actual layout ⟨count, by omega⟩ physical sameWires coefficient
        modulus environment
      let : Fintype last.1 := last.2.1
      have restored :
          (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2).1 =
              (first.2.2.record original outcome.1).1 := by
        apply Prod.ext
        · exact Row.row_actual_store layout ⟨count, by omega⟩ physical sameWires coefficient
            modulus environment _ outcome.2
        · exact Row.row_actual_hidden layout ⟨count, by omega⟩ physical sameWires coefficient
            modulus environment _ outcome.2
      exact restored.trans (ih (by omega) original outcome.1)

/-- Every actual full-width outcome restores the complete caller and service state. -/
lemma mac_actual_state (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1 = original := by
  cases width with
  | zero => intros; rfl
  | succ width =>
      exact mac_prefix_actual_state layout physical sameWires coefficient modulus
        environment (width + 1) le_rfl

/-- The same complete correlated execution retains every actual chronological path. -/
lemma mac_actual_blocks (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ result, (((program physical sameWires layout coefficient modulus).execute environment
      Reference state).block result).matrix =
        ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : chosen.1,
          if sourceFullRetainedRecord chosen.2.2.record original outcome = result then
            referenceLift Reference (chosen.2.2.operator (original.1, original.2.1) outcome) *
              (state.block original).matrix *
                (referenceLift Reference
                  (chosen.2.2.operator (original.1, original.2.1) outcome)).conjTranspose
          else 0 := by
  dsimp only
  let chosen := actual physical sameWires environment layout coefficient modulus
  let : Fintype chosen.1 := chosen.2.1
  exact chosen.2.2.blocks Reference state

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC
