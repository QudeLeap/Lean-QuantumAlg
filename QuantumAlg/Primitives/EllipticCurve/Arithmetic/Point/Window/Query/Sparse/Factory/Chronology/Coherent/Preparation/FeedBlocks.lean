/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.FedRecord
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Core.Execution.Classical.Pushforward.Unitary

/-! # The actual post-Seed coherent feed retains every matrix cross term and its Unit path -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma move_native_feed_record {C D : Type} [Fintype C] [Fintype D] {R : Register}
    (state : ExecutionState C R) (seeded : ExecutionState D R) (record : C → D)
    (seed feed : UnitaryOperator R) {decision : DecidableEq D}
    (actual : seeded = @ExecutionState.mapClassical C D _ _ R decision
      (state.applyUnitary (fun _ => seed)) record) :
    seeded.applyUnitary (fun _ => feed) =
      @ExecutionState.mapClassical C D _ _ R decision
        (state.applyUnitary (fun _ => feed * seed)) record := by
  rw [actual]
  have moved := ExecutionState.applyUnitary_mapClassical_instances (first := decision)
    (result := decision) (state.applyUnitary (fun _ => seed)) record (fun _ => feed)
  exact moved.trans (congrArg (fun intermediate =>
    @ExecutionState.mapClassical C D _ _ R decision intermediate record)
      (ExecutionState.executionState_applyUnitary_comp state (fun _ => seed) (fun _ => feed)))

private def seed_and_feed_record_matrix {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {totalBits active : Nat} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (input : State ctx (S.prod Reference) (services.HiddenState × History)) :=
  let native := Seed.native physical
  let seed := UnitaryOperator.prodTensor (native.matrix environment.quantum)
    (1 : UnitaryOperator (S.prod Reference))
  let feed := selectedFeedOperator ports partition Reference
  let staged := Seed.windowSeedState physical environment (S.prod Reference) input
  let actual := Circuit.execute_unitary (allowAllocation := false) environment input native
  PLift.up (move_native_feed_record input staged _ seed feed actual)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
