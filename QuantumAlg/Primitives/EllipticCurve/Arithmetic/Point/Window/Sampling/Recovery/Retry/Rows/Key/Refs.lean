/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Prefix
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands

/-! # Typed reads of the paid rows in the actual retry context -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

open Execution
  ClassicalWorkspace Window.Source Query.Sparse.Source Query.Sparse.Source.PreparedReset
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open ClassicalRoutines.Modular.NativePower
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private def actualRetryPaidOperandRead (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (position : ChronologicalPosition scalarWidth) :
    CInputRef (RetryContext base capacity scalarWidth empty)
      (divisionOperandShape capacity) :=
  let index := Sampling.chronologicalIndex (scalarWidth + 4) position
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  divisionOperands bank.frame bank.row

/-- The verified offset and the recorded row certify the signed point of this window. -/
private lemma signed_retry_operands_domain
    {capacity scalarWidth rowCount : Nat} {ctx : RuntimeCtx .quantum}
    (witness : Input.Witness capacity scalarWidth)
    (index : Sampling.WindowIndex (scalarWidth + 4))
    (frame : WindowTables.Outer.Frame ctx capacity rowCount) (row : Fin rowCount)
    (offset : CInputRef ctx (PointEquality.RawPointShape capacity)) (store : Store ctx)
    (valid : rawOffsetDomain witness (store.read offset))
    (paid : divisionOperandDomain witness.curve (originalWindowPoint witness index)
      (store.read (divisionOperands frame row))) :
    divisionInputDomain witness (signedRowPoint witness (index.stream.val != 0)
      (originalWindowTableIndex index)) (store.read (divisionInputs frame offset row)) :=
  (original_window_factory_point witness index).symm ▸
    divisionInputDomain_of_reads witness (originalWindowPoint witness index)
      frame offset row store valid paid

private def ActualRetryRowsReady (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (witness : Input.Witness capacity scalarWidth)
    (store : Store (RetryContext base capacity scalarWidth empty)) : Prop :=
  ∀ position : ChronologicalPosition scalarWidth,
    let index := Sampling.chronologicalIndex (scalarWidth + 4) position
    let observed := actualRetryPaidOperandRead base capacity scalarWidth empty params within odd
      nontrivial position
    divisionOperandDomain witness.curve (originalWindowPoint witness index) (store.read observed)

end
end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
