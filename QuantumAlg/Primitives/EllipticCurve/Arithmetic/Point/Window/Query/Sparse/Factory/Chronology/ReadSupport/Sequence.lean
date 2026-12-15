/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport
import all QuantumAlg.Core.Execution.Interpret.Laws

/-! # Exact read support through a native operation and the actual chronological path grouping -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset

noncomputable section

variable {ctx : RuntimeCtx .quantum}
  {services : ClassicalOracleModel} {allowAllocation : Bool}
  (environment : (Call.Control.model services).Environment)
  {shape : CShape} (read : CInputRef ctx shape) (valid : shape.Value → Prop)

private def CircuitReadSupport (code : Circuit (Call.Control.model services) ctx ctx
    allowAllocation) : Prop :=
  ∀ (Reference : Register) (History : Type) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)),
    ReadSupport state read valid →
      ReadSupport (code.execute environment Reference state) read valid

private lemma circuit_seq_read_support
    (head tail : Circuit (Call.Control.model services) ctx ctx allowAllocation)
    (headRead : CircuitReadSupport environment read valid head)
    (tailRead : CircuitReadSupport environment read valid tail) :
    CircuitReadSupport environment read valid (head.seq tail) := by
  intro R H _ state supported
  rw [Circuit.execute_seq]
  exact mapHistory_read_support _ _ read valid
    (tailRead R (H × head.Path) _ (headRead R H state supported))

private lemma circuit_unitary_read_support
    (native : UnitaryCircuit AlgorithmGate.model .empty ctx.quantumLayout) :
    CircuitReadSupport environment read valid
      (Circuit.unitary (allowAllocation := allowAllocation) (operations := BitWord.model)
        (classicalOracles := services) native) := by
  intro R H _ state supported returned positive
  rcases returned with ⟨store, hidden, earlier, ⟨⟩⟩
  have actual := Circuit.execute_unitary_block (allowAllocation := allowAllocation)
    environment state native store hidden earlier
  rw [actual, DensityOperator.applyUnitary_mass] at positive
  exact supported (store, (hidden, earlier)) positive

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
