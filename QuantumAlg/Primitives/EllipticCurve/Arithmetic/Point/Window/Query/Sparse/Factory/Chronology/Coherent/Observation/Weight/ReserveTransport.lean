/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reserve
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.Alignment

/-! # The actual classical reserve lifts the same original complete pure record and effect -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

attribute [local instance] Classical.decEq

private lemma window_store_event_sequence {model : ExecutionModel}
    {pre middle post : RuntimeCtx model.kind}
    (reserve : Circuit model pre middle true) (windows : Circuit model middle post true)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (input : State pre Reference (model.HiddenState × History)) (event : Store post → Bool) :
    ((reserve.seq windows).execute environment Reference input).effectWeight
        (fun record => recordEventEffect _ event record.1) =
      (windows.execute environment Reference (reserve.execute environment Reference input)
        ).effectWeight (fun record => recordEventEffect _ event record.1) := by
  rw [Circuit.execute_seq]
  exact State.effectWeight_mapHistory (windows.execute environment Reference
    (reserve.execute environment Reference input)) _ _

/-- An actual singleton transport determines the two recorded weights across the same sequence. -/
private lemma singleton_sequence_observed_weight {model : ExecutionModel}
    {pre middle final : RuntimeCtx model.kind}
    (reserve : Circuit model pre middle true) (windows : Circuit model middle final true)
    (environment : model.Environment) (Reference : Register) {History : Type} [Fintype History]
    (event : Store final → Bool)
    (original : Store pre × (model.HiddenState × History))
    (retained : Store middle × (model.HiddenState × (History × reserve.Path)))
    (density : DensityOperator (pre.register.prod Reference))
    (liftedDensity : DensityOperator (middle.register.prod Reference))
    (transport : reserve.execute environment Reference
      (MeasurementCells.retainedSingleton original density) =
      MeasurementCells.retainedSingleton retained liftedDensity) :
    (windows.effectPullback environment Reference
      (fun returned => recordEventEffect _ event returned.1) retained).weight liftedDensity =
    ((reserve.seq windows).effectPullback environment Reference
      (fun returned => recordEventEffect _ event returned.1) original).weight density := by
  have collected := window_store_event_sequence reserve windows environment Reference
    (MeasurementCells.retainedSingleton original density) event
  rw [transport] at collected
  have last := single_record_event_weight windows environment Reference event retained liftedDensity
  have first := single_record_event_weight (reserve.seq windows) environment Reference event
    original density
  exact last.symm.trans (collected.symm.trans first)

private lemma reserved_observed_weight {model : ExecutionModel}
    {pre final : RuntimeCtx model.kind} (dimension : ℕ+) (count : Nat)
    (windows : Circuit model (MeasurementCells.context pre dimension count) final true)
    (environment : model.Environment) (Reference : Register)
    {History : Type} [Finite History] (event : Store final → Bool)
    (original : Store pre × (model.HiddenState × History)) (basis : pre.register.Index)
    (reference : NormalizedVector Reference) :
    let reserve := MeasurementCells.allocate (model := model) pre dimension count
    let retained := (MeasurementCells.pushStore dimension count original.1,
      (original.2.1, (original.2.2, MeasurementCells.reservePath (model := model)
        pre dimension count)))
    let lifted := MeasurementCells.basisEquiv pre dimension count basis
    (windows.effectPullback environment Reference
      (fun returned => recordEventEffect _ event returned.1) retained).weight
        (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket lifted)
          reference)) =
      ((reserve.seq windows).effectPullback environment Reference
        (fun returned => recordEventEffect _ event returned.1) original).weight
          (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket basis)
            reference)) := by
  let _ := Fintype.ofFinite History
  intro reserve retained lifted
  let density := DensityOperator.ofPure (NormalizedVector.prodTensor
    (NormalizedVector.ket basis) reference)
  let liftedDensity := DensityOperator.ofPure (NormalizedVector.prodTensor
    (NormalizedVector.ket lifted) reference)
  have allocated := MeasurementCells.reserve_pure_record environment Reference dimension count
    original basis reference
  exact singleton_sequence_observed_weight reserve windows environment Reference event original
    retained density liftedDensity allocated

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
