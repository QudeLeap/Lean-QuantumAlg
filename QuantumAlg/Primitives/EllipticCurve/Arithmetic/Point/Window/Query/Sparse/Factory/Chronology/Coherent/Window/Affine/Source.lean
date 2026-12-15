/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Point.Successor
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Head.Column

/-! # The original affine input and successor use the actual physical bank labels -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace AllocationSource Query.Sparse.Sequence ClassicalAlgorithms.Modular
open ClassicalAlgorithms.EllipticCurve ClassicalRoutines.EllipticCurve Window.Source
open ClassicalRoutines.EllipticCurve.WindowTables
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

private structure OriginalAffineColumnInputs
    (params : Arithmetic.Sparse.Parameters) (capacity scalarWidth : Nat) where
  witness : Input.Witness capacity scalarWidth
  offset : CShape.Value (PointEquality.RawPointShape capacity)
  branch : originalCompleteBranch scalarWidth
  position : ChronologicalPosition scalarWidth
  sameModulus : Arithmetic.Sparse.modulus params = witness.curve.field.modulus
  large : FirstWindowLargeOrder witness
  valid : rawOffsetDomain witness offset
  good : originalFirstGoodEvent witness offset branch = true

private lemma terminal_column_width
    {params : Arithmetic.Sparse.Parameters} {capacity rowCount high low : Nat}
    {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer) :
    (bankTerminalColumnData bank).physical.width = high + low := by
  let table := terminalTableFrame outer capacity high low
  let feedback := terminalFeedbackFrame table.1 capacity low
  exact bank_column_width bank table.2 feedback.2

private def original_field_specification {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} (data : OriginalAffineColumnInputs params capacity scalarWidth) :
    ModulusSpec capacity :=
  data.witness.curve.field

/-- Encode both coordinates of the already selected affine point. -/
private def affine_point_coordinate_words {capacity : Nat} (curve : CurveSpec capacity)
    (point : AffinePoint curve.curve) : Fin (2 ^ capacity) × Fin (2 ^ capacity) :=
  (coordinateWord curve point.x, coordinateWord curve point.y)

private def current_original_words {params : Arithmetic.Sparse.Parameters}
    {capacity scalarWidth : Nat} (data : OriginalAffineColumnInputs params capacity scalarWidth) :
    Fin (2 ^ capacity) × Fin (2 ^ capacity) :=
  let original := sparsePrefixAffine data.witness data.offset data.branch data.position.val
  let curve := data.witness.curve
  @affine_point_coordinate_words capacity curve original

private def affine_input_basis
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : Reference.Index) : (outer.register.prod Reference).Index :=
  let words := current_original_words data
  bank_source_basis bank Reference (clearedPointLabel words.1 words.2) reference

private abbrev PaidNativeIndex (outer : RuntimeCtx .quantum) (capacity high low : Nat)
    (Reference : Register) :=
  ((sparseSeededContext outer capacity high low).register.prod Reference).Index

private def affine_fed_basis
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) {S Rest : Register}
    (digits : S.Index ≃ (Qubits (seedActiveWidth high low)).Index × Rest.Index)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :
    PaidNativeIndex outer capacity high low (S.prod Reference) :=
  let words := current_original_words data
  let moved := sparseSeedBoundaryPorts (capacity := capacity) (high := high) (low := low) ports
  let physical := (bankTerminalColumnData bank).physical
  fedClearedHeadBasis physical moved digits Reference words.1 words.2 reference

private def affine_successor_basis
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (fed : PaidNativeIndex outer capacity high low Reference) :
    PaidNativeIndex outer capacity high low Reference :=
  chronologicalPointSuccessor (bankTerminalColumnData bank).physical data.witness data.offset
    data.branch data.position Reference fed

private def affine_native_result_basis
    {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount high low total before later scalarWidth : Nat} {outer : RuntimeCtx .quantum}
    (bank : BankScopeProgramData params capacity rowCount high low outer)
    (ports : Ports outer total (seedActiveWidth high low)) {S : Register}
    (coordinates : S.Index ≃ (Qubits (before + (seedActiveWidth high low + later))).Index)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (reference : (S.prod Reference).Index) :=
  let digits := sourceSegmentPartition (S := S) (before := before)
    (active := seedActiveWidth high low) (later := later) coordinates
  let fed := affine_fed_basis bank ports digits Reference data reference
  affine_successor_basis bank (S.prod Reference) data fed

private lemma scope_register_after_two_insertions {model : ExecutionModel}
    {outer : RuntimeCtx model.kind} (first last : List CShape) (reference : Register) :
    let mid := (terminalFrameFrom (Transport.id outer) rfl first).1
    let inner := (terminalFrameFrom (Transport.id mid) rfl last).1
    outer.register.prod reference = inner.register.prod reference :=
  let mid := (terminalFrameFrom (Transport.id outer) rfl first).1
  let enter := (terminalScopeRegister (model := model) (Transport.id outer) rfl first).symm
  let behind := (terminalScopeRegister (model := model) (Transport.id mid) rfl last).symm
  congrArg (fun register => register.prod reference) (enter.trans behind)

private lemma paid_inserted_frame_register {outer : RuntimeCtx .quantum}
    {capacity high low : Nat} (services : ClassicalOracleModel) (reference : Register) :
    outer.register.prod reference =
      (sparseSeededContext outer capacity high low).register.prod reference :=
  scope_register_after_two_insertions (model := Call.Control.model services) (outer := outer)
    (Outer.tableShapes capacity (2 ^ (high + low + 1)))
    (Sampling.Storage.shapes (.shared capacity) (2 ^ low)) reference

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
