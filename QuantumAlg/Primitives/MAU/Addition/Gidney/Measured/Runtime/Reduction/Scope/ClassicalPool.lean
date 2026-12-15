/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.ClassicalPool

/-! # Exact named operation envelope through the actual scoped reduction -/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope

noncomputable section

open Execution ClassicalWorkspace Instrument ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- The actual workspace row retains the full literal classical coordinate allowance. -/
lemma actual_classicalLedger_le (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := program layout wide physical sameWires modulus offset
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      classicalLedger (code.eventTrace (chosen.2.2.record original outcome).2) ≤
        codeClassicalBudget width := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome,
        classicalLedger (code.eventTrace (chosen.2.2.record original outcome).2) ≤
        codeClassicalBudget width
  unfold program actual recordedWithCells withCellsWithQuantumWires
  apply recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    have counted := code_classicalLedger_le (oracles := oracles) (services := services)
      layout wide physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
      (bank cells distinct).output
      (separated cells distinct transport fresh modulus offset).toBodySeparated original.1 outcome
    change classicalLedger ((Reduction.code layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
      (bank cells distinct).output).eventTrace
        (codeRecord layout wide physical
          (sameWires.trans (quantumLayout_wires_of_quantumWires same))
          (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
          (bank cells distinct).output original.1 outcome).2) ≤ codeClassicalBudget width
    exact counted

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope
