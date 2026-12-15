/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Sequence
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Retry.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Load.Execution

/-! # Circuits used by both the verification and the success proofs -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery
open Arithmetic.Point.RuntimeBank.Factory.Prepared
open Arithmetic.Point.RuntimeBank.Factory.Prepared.Tables.Query

variable (base : RuntimeCtx .quantum) (w s : Nat) (positive : Nat.lt 0 w)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (source : CInputRef base (Input.shape w s))

private abbrev openingWindows (model : ClassicalOracleModel) :=
  let reserve := MeasurementCells.allocate (model := StoredWordInput.model model)
    (PreparedContext base w s empty) 2 (scheduleResultCount (Nat.add s 4))
  let windows := sequenceCode (checkedFirstWindow base w s positive empty model source)
    (schedule (Nat.add s 4))
  reserve.seq windows

private abbrev initialSample (model : ClassicalOracleModel) :=
  (Load.withCoordinates base w s (rows s) empty model source).seq
    (openingWindows base w s positive empty source model)

private abbrev allocateChecks (model : ClassicalOracleModel) :=
  RetainedCells.allocate (model := StoredWordInput.model model)
    (ScheduledContext base w s empty) (verificationShapes w s)

private abbrev reloadSample (model : ClassicalOracleModel) :=
  let bank := checkedBank base w s empty source
  checkedReload bank (checkedBorrowed base w s empty source)
    (checkedOffset base w s empty) (checkedReset base w s empty) model

private abbrev resample (model : ClassicalOracleModel) :=
  sequenceCode (checkedRetryWindow base w s positive empty model source)
    (schedule (Nat.add s 4))

private abbrev measuredPair :=
  pairedRecoveryInput (checkedResult base w s empty)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
