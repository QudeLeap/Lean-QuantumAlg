/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.BorrowedInput
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Window

/-! # Work keys stay separate under the real bank transports -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution ClassicalWorkspace ClassicalAlgorithms.Modular ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open PreparedReset

private abbrev KeysSeparated (writes reads : List StorageKey) : Prop :=
  ∀ key ∈ writes, key ∉ reads

private lemma transported_work_free {prior current : RuntimeCtx .quantum}
    {width rows : Nat} {shape : CShape}
    (lift : Transport prior current) (frame : WindowTables.Outer.Frame prior width rows)
    (view : WindowTables.Outer.Frame current width rows)
    (same : view = frame.transport lift) (read : CInputRef prior shape)
    (free : KeysSeparated frame.workKeys read.storageKeys) :
    KeysSeparated view.workKeys (lift.liftInput read).storageKeys := by
  rw [same, WindowTables.Outer.Frame.workKeys_transport, Transport.liftInput_storageKeys]
  exact free

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = [])
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private lemma retained_retry_work_free {shape : CShape} (input : CInputRef base shape)
    (index : Sampling.WindowIndex (scalarWidth + 4)) :
    let bank := chronologicalBankProgramData base capacity scalarWidth empty params within odd
      nontrivial index
    let resident := retainWindowBankData bank (scalarWidth + 4)
    KeysSeparated resident.frame.workKeys
      (originalRetainedRead base capacity scalarWidth empty input).storageKeys := by
  let count := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  have free := original_factory_work_avoids_borrowed base capacity scalarWidth count empty input
  exact retained_work_free_for_read bank (scalarWidth + 4)
    (originalPreparedRead base capacity scalarWidth empty input) free

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
