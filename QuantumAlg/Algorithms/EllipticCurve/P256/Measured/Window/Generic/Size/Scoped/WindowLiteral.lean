/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Program
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Later.Window
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.Bank
import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.Size.Scoped.NonQuery

/-! # Literal static bounds on each actual opening and paid P-256 window -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Query.Sparse.Source Arithmetic.Point.Window.Query.Sparse.Sequence
open Arithmetic.Point.Window.Sampling.Recovery
open Arithmetic.Point.Window.Query.Sparse.Sequence.BankScopeProgramData
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

variable (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
  (services : ClassicalOracleModel)

private lemma p256_scoped_physical_window_static_le
    {outer : RuntimeCtx .quantum} {rows high low : Nat}
    (bank : BankScopeProgramData SparseInstance.parameters 256 rows high low outer)
    (ports : Ports outer 260 (high + low + 1)) (scratch : CWriteRef outer (.finite 2)) :
    let reset := actualWindowResetCode ports scratch services
    let inverse := QuantumFourierTransform.Semiclassical.Window.liftedInverse
      (operations := BitWord.model) (services := services) (allowAllocation := true) ports
    let body := bank.bankWithScopedQueries services SparseInstance.reflectionProgram
    (reset.seq (body.seq inverse)).size ≤ 108024934724 :=
  scoped_window_with_literal_query_and_table_size bank services ports scratch

private lemma p256_scoped_first_window_static_le
    (index : Arithmetic.Point.Window.Sampling.WindowIndex 260) :
    (p256ScopedWindowAt base empty services index).size ≤ 108024934724 := by
  let first := chronologicalBankProgramData base 256 256 empty SparseInstance.parameters
    p256_width p256_odd p256_nontrivial index
  let ports := retainedWindowPorts first 260 index.start (chronological_window_within index 256)
  exact p256_scoped_physical_window_static_le services (retainWindowBankData first 260)
    ports (MeasurementCells.reference _ 2 521 0)

private lemma p256_scoped_paid_window_static_le
    (index : Arithmetic.Point.Window.Sampling.WindowIndex 260) :
    (p256ScopedLaterWindowAt base empty services index).size ≤ 108024934724 :=
  p256_scoped_physical_window_static_le services
    (retryWindowData base 256 256 empty SparseInstance.parameters p256_width p256_odd
      p256_nontrivial index)
    (retryWindowPorts base 256 256 empty SparseInstance.parameters p256_width p256_odd
      p256_nontrivial index)
    (retryResetResult base 256 256 empty)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
