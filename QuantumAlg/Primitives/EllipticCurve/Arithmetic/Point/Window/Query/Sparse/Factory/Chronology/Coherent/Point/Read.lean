/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Complete
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Chain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Outcome
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record.Read

/-! # The complete actual arithmetic return preserves earlier measurement cells -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  (column : WindowProgramData params capacity high low ctx bounded)
  {services : ClassicalOracleModel} {shape : CShape} (read : CInputRef ctx shape)
  (free : CommonChainReadFree column read)

include free in
private lemma original_point_query_read (index : Fin 6) (store : Store ctx)
    (outcome : column.source.Outcome (services := services) index) :
    (column.source.record params column.physical.within index store outcome).1.read read =
      store.read read :=
  query_record_preserves_input column.physical.within column.source index read free.query.output
    free.query.mask free.query.parity free.query.temporary store outcome

include free in
private lemma original_first_point_record_read {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (paths : column.source.Outcome (services := services) 0 ×
      column.source.Outcome (services := services) 1)
    (reset : Call.ResetOutcome (services := services) column.physical.frame) :
    (column.source.fullClearedRecord (services := services) column.physical original
      paths reset).1.read read = original.1.read read := by
  let first := column.source.enabledQueryOriginal column.physical original paths
  let query0 := column.source.record params column.physical.within 0 original.1 paths.1
  have atFirst : first.1.read read = original.1.read read :=
    (original_point_query_read column read free 1 query0.1 paths.2).trans
      (original_point_query_read column read free 0 original.1 paths.1)
  have actual := column.physical.completeRecord_read read free.call.output
    free.call.mask free.call.scratch .division first reset
  exact actual.trans atFirst

include free in
private def original_square_point_record_read {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (reset : Call.ResetOutcome (services := services) column.physical.frame) :=
  let square := Inputs.point_enabled_square_record_store
    (services := services) column.physical original reset
  let cleared := Call.Sparse.Multiplication.normalClearCallReturned_store
    (services := services) column.physical original reset
  let observed := Call.Sparse.Multiplication.sparse_multiplication_normal_returned_read
    (services := services) column.physical read free.call.output free.call.mask
    free.call.scratch original reset
  PLift.up ((congrArg (fun store : Store ctx => store.read read) (square.trans cleared)).trans
    observed)

include free in
private lemma original_point_tail_read {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome) :
    (Inputs.pointTailRecord (services := services) column.physical column.source original
      outcome).1.read read = original.1.read read := by
  let fourth := Inputs.fourthGroupRecord (services := services) column.physical column.source
    original outcome.1
  let fifth := column.source.record params column.physical.within 4 fourth.1 outcome.2.1
  have fourthRead : fourth.1.read read = original.1.read read :=
    original_point_query_read column read free 3 original.1 outcome.1.1
  have fifthRead := original_point_query_read column read free 4 fourth.1 outcome.2.1
  have sixthRead := original_point_query_read column read free 5 fifth.1 outcome.2.2.1
  exact sixthRead.trans (fifthRead.trans fourthRead)

include free in
private def original_complete_point_read {History : Type}
    (original : Store ctx × (services.HiddenState × History))
    (outcome : CompletePointOutcome column.physical column.source (services := services)) :=
  let paths := outcome.1.1.1.1
  let firstReset := outcome.1.1.1.2
  let third := outcome.1.1.2
  let secondReset := outcome.1.2.2.2.1.2
  let first := Inputs.pointFirstRecord (services := services) column.physical column.source
    original (paths, firstReset)
  let afterThird := Inputs.pointThirdRecord (services := services) column.physical column.source
    original ((paths, firstReset), third)
  let square := Inputs.pointMultiplicationRecord (services := services) column.physical
    column.source original outcome.1
  let firstRead := original_first_point_record_read column read free original paths firstReset
  let thirdRead := original_point_query_read column read free 2 first.1 third
  let squareRead := (original_square_point_record_read column read free afterThird
    secondReset).down
  PLift.up ((original_point_tail_read column read free square outcome.2).trans
    (squareRead.trans (thirdRead.trans firstRead)))

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
