/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Instrument.Naturality
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Preparation.Segments.Factor

/-! # Saved source preparation as a reference action -/

namespace QuantumAlg.Execution.ReferenceNatural

open QuantumFourierTransform.Semiclassical.Window.Source

/-- A reference-natural circuit commutes with the saved source action on the same state. -/
private lemma savedPreparation_commutes
    {ctx : RuntimeCtx .quantum} {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {allowAllocation : Bool}
    {code : Circuit (.quantum gates oracles operations services) ctx ctx allowAllocation}
    {environment : (ExecutionModel.quantum gates oracles operations services).Environment}
    (natural : ReferenceNatural code environment) {S Rest : Register} {active : Nat}
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    (tail : UnitaryOperator Rest) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx (S.prod Reference) (services.HiddenState × History)) :
    code.execute environment (S.prod Reference) (state.applyUnitary (fun _ =>
      savedPreparation (ctx := ctx) partition Reference
        (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference)))) =
      (code.execute environment (S.prod Reference) state).applyUnitary (fun _ =>
        savedPreparation (ctx := ctx) partition Reference
          (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference))) := by
  let action : UnitaryOperator (S.prod Reference) := UnitaryOperator.prodTensor
    (UnitaryOperator.reindex partition.symm
      (UnitaryOperator.prodTensor (1 : UnitaryOperator (Qubits active)) tail))
    (1 : UnitaryOperator Reference)
  have covariance := natural (S.prod Reference) action state
  have same : savedPreparation (ctx := ctx) partition Reference
      (UnitaryOperator.prodTensor tail (1 : UnitaryOperator Reference)) =
      UnitaryOperator.prodTensor (1 : UnitaryOperator ctx.register) action :=
    window_source_savedPreparation_reference partition Reference tail
  simpa only [same] using covariance

end QuantumAlg.Execution.ReferenceNatural
