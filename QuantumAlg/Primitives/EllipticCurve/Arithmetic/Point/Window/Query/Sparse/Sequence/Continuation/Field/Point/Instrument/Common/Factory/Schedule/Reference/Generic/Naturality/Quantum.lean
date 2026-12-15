/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Core.Execution.Interpret.Laws
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum.Matrix

/-! # Reference naturality of actual local quantum instructions

The real local unitary and Z readout keep the complete path and the
conjugation law on an arbitrary external reference.
-/

namespace QuantumAlg

noncomputable section

attribute [local instance] Classical.decEq

namespace Execution

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

/-- The actual unitary instruction and its complete path retain reference naturality. -/
private lemma unitary_reference_natural
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceNatural
      (Circuit.unitary (allowAllocation := allowAllocation) (operations := operations)
        (classicalOracles := services) program) environment := by
  intro Reference operator History _ state
  rw [Circuit.execute_unitary, Circuit.execute_unitary, ExecutionState.local_reference_unitary]
  exact classical_unitary _ _ _

/-- The actual Z instruction, output cell and full observed path retain reference naturality. -/
private lemma measureZ_reference_natural
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceNatural
      (Circuit.measureZ (allowAllocation := allowAllocation) (gates := gates) (oracles := oracles)
        (operations := operations) (classicalOracles := services) wire output) environment := by
  intro Reference operator History _ state
  rw [Circuit.execute_measureZ, Circuit.execute_measureZ]
  exact (congrArg (fun current : ExecutionState
      ((Store ctx × (services.HiddenState × History)) ×
        Fin (ctx.quantumLayout.wire wire).dimension) (ctx.register.prod Reference) =>
      current.mapClassical (fun entry =>
        (entry.1.1.write output (.finite entry.2),
          (entry.1.2.1, (entry.1.2.2, entry.2)))))
    (ExecutionState.local_measurement_reference_unitary (R := ctx.register) state
      (fun basis => basis wire) operator)).trans (classical_unitary _ _ _)

end Execution

end

end QuantumAlg
