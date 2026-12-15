/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Core.Execution.Random.Kernel
import all QuantumAlg.Core.Execution.Classical.Step
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Reference naturality of actual stochastic classical instructions

The actual kernel weights each complete original classical record, including
the persistent service state, by its declared outcome probability. An external
unitary commutes with those scalar weights and the actual output record map.
Every overwritten Store fiber and actual next hidden state is retained
[dW19, qcnotes.tex:5381,5405,5409].
-/

namespace QuantumAlg.Execution

noncomputable section

attribute [local instance] Classical.decEq

/-- Actual stochastic weights commute with a fixed unitary on the complete quantum register. -/
private lemma kernelChoice_constant_unitary
    {C Outcome : Type} [Fintype C] [Fintype Outcome] {R : Register}
    (state : ExecutionState C R) (transition : C → PMF Outcome)
    (operator : UnitaryOperator R) :
    kernelChoice (state.applyUnitary (fun _ => operator)) transition =
      (kernelChoice state transition).applyUnitary (fun _ => operator) := by
  apply ExecutionState.ext
  rintro ⟨value, outcome⟩
  apply DensityOperator.ext
  simp only [kernelChoice_block_matrix, ExecutionState.applyUnitary_block,
    DensityOperator.applyUnitary_matrix, Matrix.mul_smul, Matrix.smul_mul]

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum} {allowAllocation : Bool}

/-- The actual granted native instruction retains every external-reference coherence. -/
private lemma classical_reference_natural
    (application : operations.Application ctx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceNatural
      (Circuit.classical (allowAllocation := allowAllocation)
        (model := .quantum gates oracles operations services) application) environment := by
  intro Reference operator History _ state
  rw [Circuit.execute_classical, Circuit.execute_classical]
  exact (congrArg (fun current : ExecutionState
      ((Store ctx × (services.HiddenState × History)) ×
        (operations.outputShape application.token).Value) (ctx.register.prod Reference) =>
      current.mapClassical (fun entry =>
        (entry.1.1.write application.output entry.2,
          (entry.1.2.1, (entry.1.2.2, entry.2)))))
    (kernelChoice_constant_unitary (R := ctx.register.prod Reference) state
      (fun entry => operations.evaluate application.token (entry.1.read application.input))
      (UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator))).trans
        (classical_unitary _ _ _)

/-- The real query updates its persistent state without acting on the external reference. -/
private lemma classicalQuery_reference_natural
    (application : services.Application ctx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    ReferenceNatural
      (Circuit.classicalQuery (allowAllocation := allowAllocation)
        (model := .quantum gates oracles operations services) application) environment := by
  intro Reference operator History _ state
  rw [Circuit.execute_classicalQuery, Circuit.execute_classicalQuery]
  dsimp only [queryStep]
  exact (congrArg (fun current : ExecutionState
      ((Store ctx × (services.HiddenState × History)) ×
        (services.HiddenState × (services.outputShape application.query).Value))
          (ctx.register.prod Reference) =>
      current.mapClassical (fun entry =>
        (entry.1.1.write application.output entry.2.2,
          (entry.2.1, (entry.1.2.2, entry.2.2)))))
    (kernelChoice_constant_unitary (R := ctx.register.prod Reference) state
      (fun entry => services.transition environment.classical application.query entry.2.1
        (entry.1.read application.input))
      (UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) operator))).trans
        (classical_unitary _ _ _)

end

end QuantumAlg.Execution
