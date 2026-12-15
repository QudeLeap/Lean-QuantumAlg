/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.ZeroRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reserve

/-! # The actual zero-branch reset returns one chronological record on an exact basis -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window

noncomputable section

attribute [local instance] Classical.decEq

private instance resetRecordDimensionNeZero (dimension : ℕ+) : NeZero (dimension : Nat) :=
  ⟨Nat.ne_of_gt dimension.property⟩

private lemma reset_basis_wire_supported {ctx : RuntimeCtx .quantum} {Reference : Register}
    {History : Type} [Fintype History] (original : Store ctx × History)
    (basis : (ctx.register.prod Reference).Index)
    (wire : Fin ctx.systemCount) (zero : basis.1 wire = 0) :
    QuditShift.WireSupported wire 0
      (MeasurementCells.retainedSingleton original (DensityOperator.ofPure
        (NormalizedVector.ket basis))) := by
  intro result left right refLeft refRight different
  have absent : (left, refLeft) ≠ basis := by
    intro same
    exact different ((congrArg (fun value => value.1 wire) same).trans zero)
  by_cases same : result = original
  · simp only [MeasurementCells.retainedSingleton, ExecutionState.ofValue_block,
      ite_eq_left same, DensityOperator.ofPure_matrix, NormalizedVector.ket_apply,
      ite_eq_right absent, zero_mul]
  · simp only [MeasurementCells.retainedSingleton, ExecutionState.ofValue_block,
      ite_eq_right same, DensityOperator.zero_matrix, Matrix.zero_apply]

private def chronological_reset_pure_record {ctx : RuntimeCtx .quantum}
    {totalBits active : Nat} (ports : Ports ctx totalBits active)
    (scratch : CWriteRef ctx (.finite 2)) (services : ClassicalOracleModel)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (original : Store ctx × (services.HiddenState × History))
    (basis : (ctx.register.prod Reference).Index) (clear : ∀ bit, basis.1 (ports.wires bit) = 0) :=
  let density := DensityOperator.ofPure (NormalizedVector.ket basis)
  let initial := MeasurementCells.retainedSingleton original density
  let record (entry : Store ctx × (services.HiddenState × History)) :=
    let returned := chronologicalZeroResetRecord ports scratch services entry.1
    (returned.1, (entry.2.1, (entry.2.2, returned.2)))
  let reset := chronological_zero_reset_execute ports scratch services environment Reference
    initial (fun bit => reset_basis_wire_supported original basis (ports.wires bit) (clear bit))
  PLift.up (reset.trans (MeasurementCells.map_retained_singleton original density record))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
