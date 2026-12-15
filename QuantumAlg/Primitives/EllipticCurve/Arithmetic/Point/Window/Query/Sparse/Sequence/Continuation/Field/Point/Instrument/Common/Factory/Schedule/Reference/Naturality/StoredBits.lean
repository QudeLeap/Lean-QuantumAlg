/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.Naturality.Quantum
import all QuantumAlg.Components.Encoded.Circuit.Stored.Bits

/-! # Reference naturality of the complete paid stored-bit native schedule

Both scratch clears, every actual paid copy and every selected native arm stay
inside the original program and its complete record map. The exact full-state
execution equation commutes with arbitrary external-reference action even when
input reads overlap scratch [dW19, qcnotes.tex:5381,5405,5409,5420].
-/

namespace QuantumAlg.EncodedBit.StoredBits

noncomputable section

open Execution

attribute [local instance] Classical.decEq

/-- Original dirty scratch, every source read and all actual paths retain reference covariance. -/
private lemma code_reference_natural {n : Nat} {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (native : Fin n → UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout)
    (input : Fin n → CInputRef ctx .bit) (scratch : CWriteRef ctx .bit)
    (environment : (model services).Environment) (allowAllocation : Bool := true) :
    ReferenceNatural (code native input scratch (allowAllocation := allowAllocation))
      environment := by
  intro Reference operator History _ state
  rw [code_execute (allowAllocation := allowAllocation),
    code_execute (allowAllocation := allowAllocation)]
  refine (congrArg (fun current : State ctx Reference (services.HiddenState × History) =>
    current.mapClassical (fun entry =>
      let result := record (allowAllocation := allowAllocation) native input scratch entry.1
      (result.1, (entry.2.1, (entry.2.2, result.2)))))
    (ExecutionState.local_reference_unitary state
      (fun entry => (selected native input scratch entry.1).matrix environment.quantum)
      operator)).trans ?_
  exact classical_unitary _ _ _

end

end QuantumAlg.EncodedBit.StoredBits
