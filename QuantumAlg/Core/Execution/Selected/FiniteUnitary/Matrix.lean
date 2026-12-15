/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Execution.Selected.FiniteUnitary
import all QuantumAlg.Core.Algorithm.ExecutionState

/-!
# Quantum marginal of stored unitary arms

Each positive finite input cell selects the native unitary on its own block.
Summing the resulting matrices retains correlations with the external reference.
-/

namespace QuantumAlg.Circuit

noncomputable section

open Execution

variable {allowAllocation : Bool} {dimension : ℕ+}
variable {gates : GateModel} {oracles : OracleModel}
  {operations : ClassicalOpModel} {classicalOracles : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The complete reference matrix is the sum over the original classical blocks. -/
public lemma finiteSelectedUnitary_quantumMarginal_matrix
    (input : CInputRef ctx (.finite dimension))
    (program : Fin dimension → UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations classicalOracles).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (classicalOracles.HiddenState × History)) :
    ((finiteSelectedUnitary (allowAllocation := allowAllocation) input program).execute
      environment Reference state).quantumMarginal.matrix =
      ∑ entry : Store ctx × (classicalOracles.HiddenState × History),
        (DensityOperator.applyUnitary
          (UnitaryOperator.prodTensor
            ((program (entry.1.read input).toFin).matrix environment.quantum)
            (1 : UnitaryOperator Reference)) (state.block entry)).matrix :=
  congrArg DensityOperator.matrix
    (finiteSelectedUnitary_quantumMarginal (allowAllocation := allowAllocation)
      input program environment state)

end

end QuantumAlg.Circuit
