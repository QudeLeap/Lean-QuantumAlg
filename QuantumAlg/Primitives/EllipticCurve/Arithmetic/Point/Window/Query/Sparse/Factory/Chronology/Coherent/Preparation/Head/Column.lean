/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.FedRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Preparation.Seed.Operator
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Feed.Column
import all QuantumAlg.Core.Base.Gate.Columns

/-! # The same actual head operator sends a legal pure source column to its selected point ket -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private lemma normalized_native_column {R : Register}
    (operator : UnitaryOperator R) (first last : NormalizedVector R)
    (action : operator.apply first = last) :
    HilbertOperator.applyVec (operator : HilbertOperator R) first = last.vec :=
  congrArg (fun vector : NormalizedVector R => vector.vec) action

private def original_fed_seed_column {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {totalBits active : Nat} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register)
    (first second : Fin (2 ^ capacity)) (flags : Frame.Controls)
    (tail : Address × Extra capacity) (reference : (S.prod Reference).Index) :=
  let label : (ctx.register.prod (S.prod Reference)).Index :=
    (Seed.basis physical (Seed.seeded physical first second flags tail), reference)
  let input : (ctx.register.prod (S.prod Reference)).Index :=
    (Seed.basis physical (Seed.blank first second flags tail), reference)
  let seed := seed_blank_normalized_reference physical environment.quantum
    first second flags tail reference
  let placed := UnitaryOperator.prodTensor ((Seed.native physical).matrix environment.quantum)
    (1 : UnitaryOperator (S.prod Reference))
  let firstColumn := normalized_native_column placed (NormalizedVector.ket input)
    (NormalizedVector.ket label) seed
  let secondColumn := selected_feed_ket ports partition Reference label
  PLift.up (HilbertOperator.applyVec_two_exact firstColumn secondColumn)

private def original_fed_cleared_column {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {totalBits active : Nat} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (ports : Ports ctx totalBits active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register)
    (first second : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :=
  let flags : Frame.Controls := (false, (false, false))
  let last : Address × Extra capacity := (0, 0)
  original_fed_seed_column physical ports partition environment Reference
    first second flags last reference

private def fedClearedHeadBasis {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {total active : Nat} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (ports : Ports ctx total active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index) (Reference : Register)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :
    (ctx.register.prod (S.prod Reference)).Index :=
  selectedFeedBasis ports partition Reference
    (Seed.basis physical (Seed.seeded physical input numerator (false, (false, false)) (0, 0)),
      reference)

private def clearedSeededHeadBasis {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (input numerator : Fin (2 ^ capacity)) : ctx.register.Index :=
  Seed.basis physical (Seed.seeded physical input numerator (false, (false, false)) (0, 0))

private lemma native_fed_cleared_head_action {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {total active : Nat} {S Rest : Register}
    (physical : Call.Sparse.Parameters params capacity ctx) (ports : Ports ctx total active)
    (partition : S.Index ≃ (Qubits active).Index × Rest.Index)
    {services : ClassicalOracleModel} (environment : (Call.Control.model services).Environment)
    (Reference : Register)
    (input numerator : Fin (2 ^ capacity)) (reference : (S.prod Reference).Index) :
    let R := ctx.register.prod (S.prod Reference)
    let before : R.Index := (Seed.basis physical
      (Seed.blank input numerator (false, (false, false)) (0, 0)), reference)
    (nativeSeedFeedOperator physical ports partition environment Reference).applyVec
        (NormalizedVector.ket before : HilbertVector R) =
      (NormalizedVector.ket (fedClearedHeadBasis physical ports partition Reference
        input numerator reference) : HilbertVector R) :=
  (original_fed_cleared_column physical ports partition environment
    Reference input numerator reference).down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
