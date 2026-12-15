/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Rows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # A fresh offset and the carried paid operands provide each actual retry row -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling.Recovery Query.Sparse.Source.PreparedReset

private lemma read_support_of_offset_and_operands
    {ctx : RuntimeCtx .quantum} {R : Register} {H : Type} [Fintype H]
    {w scalarWidth rows : Nat} (state : State ctx R H)
    (witness : Input.Witness w scalarWidth)
    (point : ClassicalAlgorithms.EllipticCurve.Point witness.curve)
    (frame : WindowTables.Outer.Frame ctx w rows)
    (offset : CInputRef ctx (PointEquality.RawPointShape w)) (row : Fin rows)
    (draw : ReadSupport state offset (Window.Source.rawOffsetDomain witness))
    (paid : ReadSupport state (divisionOperands frame row)
      (divisionOperandDomain witness.curve point)) :
    ReadSupport state (divisionInputs frame offset row) (divisionInputDomain witness point) := by
  intro record positive
  exact divisionInputDomain_of_reads witness point frame offset row record.1
    (draw record positive) (paid record positive)

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def retryPaidTableOperand (index : Sampling.WindowIndex (scalarWidth + 4)) :
    CInputRef (RetryContext base capacity scalarWidth empty) (divisionOperandShape capacity) :=
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  divisionOperands bank.frame bank.row

private def RetryPaidOperandDomain (witness : Input.Witness capacity scalarWidth)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    (divisionOperandShape capacity).Value → Prop :=
  divisionOperandDomain witness.curve (Window.Source.signedRowPoint witness (index.stream.val != 0)
    (Window.Source.originalWindowTableIndex index))

private def RetryPaidRows (witness : Input.Witness capacity scalarWidth)
    {R : Register} {H : Type} [Fintype H]
    (state : State (RetryContext base capacity scalarWidth empty) R H) : Prop :=
  ∀ index, ReadSupport state
    (retryPaidTableOperand base capacity scalarWidth empty params within odd nontrivial index)
    (RetryPaidOperandDomain capacity scalarWidth witness index)

private lemma retry_paid_division_domain (witness : Input.Witness capacity scalarWidth)
    {R : Register} {H : Type} [Fintype H]
    (state : State (RetryContext base capacity scalarWidth empty) R H)
    (offset : ReadSupport state (.storage (retryRawWrite base capacity scalarWidth
      empty).toCStorageRef) (Window.Source.rawOffsetDomain witness))
    (rows : RetryPaidRows base capacity scalarWidth empty params within odd nontrivial
      witness state)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
    let raw := CInputRef.storage (retryRawWrite base capacity scalarWidth empty).toCStorageRef
    let point := Window.Source.signedRowPoint witness (index.stream.val != 0)
      (Window.Source.originalWindowTableIndex index)
    ReadSupport state (divisionInputs bank.frame raw bank.row)
      (divisionInputDomain witness point) :=
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  read_support_of_offset_and_operands state witness _ bank.frame _ bank.row offset (rows index)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
