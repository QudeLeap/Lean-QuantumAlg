/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.MAC.Resources
import all QuantumAlg.Primitives.MAU.Multiplication.Gidney.Measured.Runtime.Row.ClassicalPool
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.ClassicalPool

/-! # Paid classical coordinates in the actual stored MAC -/

namespace QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC

noncomputable section

open Execution Execution.Instrument
open QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction
open scoped BigOperators

attribute [local instance] Classical.decEq

variable {oracles : OracleModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum} {width : Nat}
  {Data : Type} {encoding : BinaryLabelEncoding Data}

/-- Every actual prefix pays its real loaders, products and measured-row classical work.
-/
lemma mac_prefix_actual_classicalLedger_le (layout : Measured.Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (count : Nat) (bounded : count ≤ width) :
    let chosen := prefixActual layout physical sameWires coefficient modulus environment
      count bounded
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, classicalLedger
      ((prefixProgram layout physical sameWires coefficient modulus count bounded).eventTrace
        (chosen.2.2.record original outcome).2) ≤ count • Row.rowClassicalBudget width := by
  induction count with
  | zero =>
      intros
      simp [prefixProgram, Circuit.eventTrace, classicalLedger]
  | succ count ih =>
      dsimp only
      intro original outcome
      let first := prefixActual layout physical sameWires coefficient modulus environment
        count (by omega)
      let last := Row.actual layout ⟨count, by omega⟩ physical sameWires coefficient modulus
        environment
      let : Fintype first.1 := first.2.1
      let : Fintype last.1 := last.2.1
      change classicalLedger
        ((prefixProgram layout physical sameWires coefficient modulus count (by omega)).eventTrace
          (first.2.2.record original outcome.1).2 ++
            (Row.program layout ⟨count, by omega⟩ physical sameWires coefficient modulus).eventTrace
              (last.2.2.record (first.2.2.record original outcome.1).1 outcome.2).2) ≤ _
      rw [classicalLedger_append, succ_nsmul]
      exact add_le_add (ih (by omega) original outcome.1)
        (Row.row_actual_classicalLedger_le layout ⟨count, by omega⟩ physical sameWires coefficient
          modulus environment _ outcome.2)

/-- The complete actual MAC pays the independent public-width classical budget. -/
lemma mac_actual_classicalLedger_le (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (layout : Frame encoding width) (coefficient : CInputRef ctx (.unsignedWord width))
    (modulus : CInputRef ctx (.unsignedWord (width + 1)))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual physical sameWires environment layout coefficient modulus
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, classicalLedger
      ((program physical sameWires layout coefficient modulus).eventTrace
        (chosen.2.2.record original outcome).2) ≤ width • Row.rowClassicalBudget width := by
  cases width with
  | zero => intros; exact le_rfl
  | succ width =>
      exact mac_prefix_actual_classicalLedger_le layout physical sameWires coefficient modulus
        environment _ le_rfl

end

end QuantumAlg.MAU.Multiplication.Gidney.Measured.Runtime.MAC
