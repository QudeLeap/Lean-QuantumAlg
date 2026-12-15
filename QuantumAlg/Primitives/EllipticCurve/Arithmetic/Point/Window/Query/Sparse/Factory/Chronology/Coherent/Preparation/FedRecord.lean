/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Seed.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Record

/-! # The original Seed and selected source feed compose at the same paid record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private def seed_fed_pure_record {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {totalBits active : Nat} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (input : State ctx (S.prod Reference) (services.HiddenState × History))
    (original : Store ctx × (services.HiddenState × History))
    (first second : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) (reference : (S.prod Reference).Index)
    (blankInput : input = MeasurementCells.retainedSingleton original (DensityOperator.ofPure
      (NormalizedVector.ket (R := ctx.register.prod (S.prod Reference))
        (Seed.basis physical (Seed.blank first second flags tail), reference)))) :=
  let seed := Seed.windowSeedState physical environment (S.prod Reference) (History := History)
  let basis : (ctx.register.prod (S.prod Reference)).Index :=
    (Seed.basis physical (Seed.seeded physical first second flags tail), reference)
  let head := (original_seed_pure_record physical environment (S.prod Reference) original
    first second flags tail reference).down
  let seeded := (congrArg seed blankInput).trans head
  let feed (state : State ctx (S.prod Reference) (services.HiddenState × (History × Unit))) :=
    state.applyUnitary (fun _ => selectedFeedOperator ports partition Reference)
  let record : Store ctx × (services.HiddenState × (History × Unit)) :=
    (original.1, (original.2.1, (original.2.2, ())))
  let fed := selected_feed_pure_record ports partition Reference record basis
  PLift.up ((congrArg feed seeded).trans fed)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
