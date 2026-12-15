/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.SuperdenseCoding.Readout
public import QuantumAlg.Algorithms.SuperdenseCoding.Construction
import all QuantumAlg.Algorithms.SuperdenseCoding.Construction
import all QuantumAlg.Algorithms.SuperdenseCoding.Conditional.ReadoutLaw

/-! # The complete channel of the paid stored-message program -/

namespace QuantumAlg.SuperdenseCoding.Execution

noncomputable section

open QuantumAlg.Execution

/-- Encoding, decoding and real Z readout preserve the entire independently prescribed channel. -/
public lemma superdense_complete_channel
    (environment : model.Environment) (count : Nat) (bits : SuperdenseMessage count)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (context count) Reference (ClassicalOracleModel.empty.HiddenState × History))
    (supported : messageSupported count bits state)
    (initial : state.quantumMarginal.marginalLeft = DensityOperator.ofPure (initialState count)) :
    (((code count).execute environment) Reference state).quantumMarginal =
      DensityOperator.applyUnitary
        (UnitaryOperator.prodTensor (physicalOperator count bits) (1 : UnitaryOperator Reference))
        state.quantumMarginal :=
  native_complete_channel environment count bits state supported initial

end
end QuantumAlg.SuperdenseCoding.Execution
