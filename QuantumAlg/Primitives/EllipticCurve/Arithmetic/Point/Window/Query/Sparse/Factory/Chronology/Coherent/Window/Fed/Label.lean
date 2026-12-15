/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Column
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.SeedLabel.Clear

/-! # The selected feed gives the exact seeded complement and the active query digit -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution EncodedBit EncodedBit.WindowLookup
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma selected_feed_bank_coordinates {ctx : RuntimeCtx .quantum}
    {total active : Nat} {S Rest : Register}
    (ports : Ports ctx total active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)
    (input : (ctx.register.prod (S.prod Reference)).Index) :
    let placed := bankCoordinates ports.wires ports.qubits
    placed (selectedFeedBasis ports partition Reference input).1 =
      ((binaryEquiv active).symm (partition input.2.1).1, (placed input.1).2) :=
  (bankCoordinates ports.wires ports.qubits).apply_symm_apply _

private def original_fed_seed_complement {params : Arithmetic.Sparse.Parameters}
    {capacity total active : Nat} {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (ports : Ports ctx total active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :=
  let seed := Seed.basis physical (sparse_seeded_fields physical input numerator clearedWordFields)
  let fed := selectedFeedBasis ports partition Reference (seed, reference)
  let registers := selected_feed_bank_coordinates ports partition Reference (seed, reference)
  have complement : SamePlacedSeedComplement physical ports input numerator fed.1 :=
    (congrArg Prod.snd registers).symm
  PLift.up complement

private def original_fed_seed_raw {params : Arithmetic.Sparse.Parameters}
    {capacity total width : Nat} {ctx : RuntimeCtx .quantum} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (stream : Fin 2) (bound : width ≤ 15)
    (ports : Ports ctx total (width + 1))
    (placements : ∀ bit, ports.wires bit =
      physical.windowPlacement.position
        (((Enable.layout capacity stream width bound).source.bit bit).wire))
    (partition : S.Index ≃ (Qubits (width + 1)).Index × Rest.Index) (Reference : Register)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :=
  let seed := Seed.basis physical (sparse_seeded_fields physical input numerator clearedWordFields)
  let fed := selectedFeedBasis ports partition Reference (seed, reference)
  let complement := (original_fed_seed_complement physical ports partition Reference input
    numerator reference).down
  sparse_seeded_label_of_feed_complement physical stream bound ports placements input
    numerator clearedWordFields.1 clearedWordFields.2 0 fed.1 complement

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
