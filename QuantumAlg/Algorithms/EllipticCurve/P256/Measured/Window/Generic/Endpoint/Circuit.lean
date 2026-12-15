/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.P256.Measured.Window.Generic.ScopedWindow.Retry.Run
import all QuantumAlg.Core.Algorithm.AlgorithmRun.Borrowed.NoQuantum
import all QuantumAlg.Components.Classical.EllipticCurve.Input.Context
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output

/-! # The fixed three-attempt endpoint reads the original borrowed capacity record -/

namespace QuantumAlg.EllipticCurve.P256.Measured.Window

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.P256.Point.Window.Sampling
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Query.Sparse.Source
  (sparseRetryOutputContext)
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling.Recovery

noncomputable section

private abbrev endpointModel := StoredWordInput.model .empty

private abbrev endpointPre := Input.Context.pre .quantum 256 256

private abbrev endpointEmpty : endpointPre.quantumWires = [] :=
  Input.Context.quantumWires .quantum 256 256

private abbrev endpointInput := Input.Context.reference .quantum 256 256

private abbrev endpointPost := sparseRetryOutputContext endpointPre 256 256 endpointEmpty 3

private abbrev endpointShape := retryOutputShape 256

/-- All three attempts use the same actual runtime protocol and borrowed classical data. -/
private def endpointRun : AlgorithmRun endpointModel endpointPre endpointPost endpointShape :=
  p256ScopedRetryRun endpointPre endpointEmpty .empty endpointInput 3

private lemma endpoint_borrowed_classicalBits :
    endpointPre.residentSpace .classicalBits = 2052 :=
  Input.Context.classicalBits .quantum 256 256

private lemma endpoint_noBorrowedQuantum : endpointPre.borrowedQuantumWires = [] := by
  have contained := endpointPre.borrowedQuantumWires_sublist
  rw [endpointEmpty] at contained
  exact List.sublist_nil.mp contained

/-- The actual endpoint preserves the borrowed state jointly with the caller reference. -/
private lemma endpoint_restoresBorrowed (environment : endpointModel.Environment)
    {Reference : Register} (supplied : OracleInput .empty endpointPre Reference) :
    endpointRun.RestoresBorrowed environment supplied :=
  AlgorithmRun.restoresBorrowed_of_noBorrowedQuantum endpointRun endpoint_noBorrowedQuantum
    supplied

end

end QuantumAlg.EllipticCurve.P256.Measured.Window
