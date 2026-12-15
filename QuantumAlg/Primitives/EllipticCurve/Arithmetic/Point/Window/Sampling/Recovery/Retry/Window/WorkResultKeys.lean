/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Reads.Work
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.TransportedResultKeys
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.ReadSupport.Common.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.ResultReads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RecordKeys

/-! # Transport the original result-cell separation to the current paid work frame -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace Sampling Query.Sparse.Sequence
open ClassicalRoutines.EllipticCurve
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)

private def RetryWorkDoesNotWriteResult (index : WindowIndex (scalarWidth + 4))
    (cell : BitPosition (scalarWidth + 4)) : Prop :=
  let bank := retryWindowData base capacity scalarWidth empty params within odd nontrivial index
  KeysSeparated bank.frame.workKeys
    (retry_result_read base capacity scalarWidth empty cell).storageKeys

private lemma retry_work_does_not_write_result (index : WindowIndex (scalarWidth + 4))
    (cell : BitPosition (scalarWidth + 4)) :
    RetryWorkDoesNotWriteResult base capacity scalarWidth empty params within odd nontrivial
      index cell :=
  let old := chronologicalBankProgramData base capacity scalarWidth empty params within odd
    nontrivial index
  let free := retained_point_work_avoids_result old (scalarWidth + 4) cell
  let work := original_retry_work_keys base capacity scalarWidth empty params within odd nontrivial
    index
  let read := original_retry_result_keys base capacity scalarWidth empty cell
  key_separation_of_same_lists work read free

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
