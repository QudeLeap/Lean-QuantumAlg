/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Weight.ReservedWitness
import all QuantumAlg.Core.Execution.Instrument.Comparison.Range

/-! # The paid observation survives scoped substitution and result allocation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

private def runtimePureWeight {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post true) (environment : model.Environment) (R : Register)
    {H : Type} (event : Store post → Bool)
    (record : Store pre × (model.HiddenState × H)) (basis : pre.register.Index)
    (reference : NormalizedVector R) : ℝ :=
  (code.effectPullback environment R (fun entry => recordEventEffect _ event entry.1) record).weight
    (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket basis) reference))

private lemma single_record_same_weight {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (actual original : Circuit model pre post true) (environment : model.Environment)
    (R : Register) {H : Type} [Finite H] (event : Store post → Bool)
    (record : Store pre × (model.HiddenState × H)) (input : DensityOperator (pre.register.prod R))
    (same : Circuit.SameOutcomes environment (left := actual) (right := original)
      (fun _ => ()) (fun _ => ())) :
    (original.effectPullback environment R
        (fun returned => recordEventEffect _ event returned.1) record).weight input =
      (actual.effectPullback environment R
        (fun returned => recordEventEffect _ event returned.1) record).weight input := by
  let _ := Fintype.ofFinite H
  rw [← single_record_event_weight, ← single_record_event_weight]
  exact (Circuit.SameOutcomes.effectWeight_store environment same R
    (@ExecutionState.ofValue _ _ _ (Classical.decEq _) record input)
    (fun store _ => recordEventEffect _ event store)).symm

private lemma runtime_scoped_weight {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (actual original : Circuit model pre post true) (environment : model.Environment)
    (R : Register) {H : Type} [Finite H] (event : Store post → Bool)
    (record : Store pre × (model.HiddenState × H)) (basis : pre.register.Index)
    (same : Circuit.SameOutcomes environment (left := actual) (right := original)
      (fun _ => ()) (fun _ => ())) :
    runtimePureWeight original environment R event record basis =
      runtimePureWeight actual environment R event record basis := by
  funext reference
  exact single_record_same_weight actual original environment R event record
    (DensityOperator.ofPure (NormalizedVector.prodTensor (NormalizedVector.ket basis) reference))
    same

private lemma runtime_reserved_weight {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (count : Nat) (code : Circuit model (MeasurementCells.context pre 2 count) post true)
    (environment : model.Environment) (R : Register) {H : Type} [Finite H]
    (event : Store post → Bool) (record : Store pre × (model.HiddenState × H))
    (basis : pre.register.Index) :
    let reserve := MeasurementCells.allocate (model := model) pre 2 count
    let entry := reserved_observation_input (model := model) 2 count record
    let lifted := MeasurementCells.basisEquiv pre 2 count basis
    runtimePureWeight code environment R event entry lifted =
      runtimePureWeight (reserve.seq code) environment R event record basis :=
  funext (reserved_observed_weight 2 count code environment R event record basis)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
