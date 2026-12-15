/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Boundary.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Reserve
import all QuantumAlg.Primitives.QFT.Semiclassical.Window.Source.Sequence.Observation.Reference

/-! # The actual Seed transforms the exact full basis and retains its one record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local instance] Classical.decEq

private def unitary_pure_record {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
    (program : UnitaryCircuit gates oracles ctx.quantumLayout)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (original : Store ctx × (services.HiddenState × History))
    (before after : NormalizedVector (ctx.register.prod Reference))
    (action : (UnitaryOperator.prodTensor (program.matrix environment.quantum)
      (1 : UnitaryOperator Reference)).apply before = after) :=
  let beforeState := MeasurementCells.retainedSingleton original (DensityOperator.ofPure before)
  let opened := Circuit.execute_unitary (allowAllocation := false) environment beforeState program
  let record (entry : Store ctx × (services.HiddenState × History)) :
      Store ctx × (services.HiddenState × (History × Unit)) :=
    (entry.1, (entry.2.1, (entry.2.2, ())))
  let recordMap (state : State ctx Reference (services.HiddenState × History)) :=
    state.mapClassical record
  let operation := UnitaryOperator.prodTensor (program.matrix environment.quantum)
    (1 : UnitaryOperator Reference)
  let applied := window_source_applyUnitary_pure_record original before operation
  let carried := congrArg recordMap applied
  let replaced := congrArg (fun vector => recordMap
    (MeasurementCells.retainedSingleton original (DensityOperator.ofPure vector))) action
  let returned := MeasurementCells.map_retained_singleton original (DensityOperator.ofPure after)
    record
  PLift.up (opened.trans (carried.trans (replaced.trans returned)))

private lemma seed_blank_normalized_reference {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (environment : OracleModel.empty.Interpretation)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) {Reference : Register} (reference : Reference.Index) :
    let before := NormalizedVector.ket (R := ctx.register.prod Reference)
      (Seed.basis physical (Seed.blank input numerator flags tail), reference)
    let after := NormalizedVector.ket (R := ctx.register.prod Reference)
      (Seed.basis physical (Seed.seeded physical input numerator flags tail), reference)
    (UnitaryOperator.prodTensor ((Seed.native physical).matrix environment)
      (1 : UnitaryOperator Reference)).apply before = after := by
  intro before after
  apply NormalizedVector.ext
  intro basis
  change (UnitaryOperator.prodTensor ((Seed.native physical).matrix environment)
    (1 : UnitaryOperator Reference)).applyVec
      (before : HilbertVector (ctx.register.prod Reference)) basis = after basis
  exact congrArg (fun vector : HilbertVector (ctx.register.prod Reference) => vector basis)
    (Seed.native_blank_reference physical environment input numerator flags tail reference)

private def original_seed_pure_record {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (original : Store ctx × (services.HiddenState × History))
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) (reference : Reference.Index) :=
  let before := NormalizedVector.ket (R := ctx.register.prod Reference)
    (Seed.basis physical (Seed.blank input numerator flags tail), reference)
  let after := NormalizedVector.ket (R := ctx.register.prod Reference)
    (Seed.basis physical (Seed.seeded physical input numerator flags tail), reference)
  unitary_pure_record (Seed.native physical) environment Reference original before after
    (seed_blank_normalized_reference physical environment.quantum input numerator flags tail
      reference)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
