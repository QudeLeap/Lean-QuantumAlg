/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Retry.Runtime.Samples
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Quarter
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.Weighted

/-! # Recoverable frequency mass on the genuine opening and fresh retry schedules -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery
open Arithmetic.Point.RuntimeBank.Factory.Prepared
open Arithmetic.Point.RuntimeBank.Factory.Prepared.Tables.Query

open PreparedReset
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight

variable (base : RuntimeCtx .quantum) (w s : Nat) (positive : Nat.lt 0 w)
  (empty : RuntimeCtx.quantumWires base = List.nil) {services : ClassicalOracleModel}
  (environment : (StoredWordInput.model services).Environment)
  (source : CInputRef base (Input.shape w s)) (witness : Input.Witness w s)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  {R : Register} {H : Type} [Fintype H]

private def RuntimeOpeningBorn (state : State base R (services.HiddenState × H)) : Prop :=
  let prepared := Load.withCoordinates base w s (rows s) empty services source
  let loaded := prepared.execute environment R state
  let raw := offsetRead base w s (rows s) empty
  let windows := openingWindows base w s positive empty source services
  let results := retainedWindowResults (PreparedContext base w s empty) (s + 4)
  RecordPayoffMass loaded (fun entry => entry.1.read raw)
      (Factory.Prepared.calibratedPayoff witness) ≤
    (windows.execute environment R loaded).effectWeight
      (fun entry => sparseRecoveryEffect secret.secret results entry.1)

private def RuntimeRetryBorn
    (state : State (CheckedContext base w s empty) R (services.HiddenState × H)) : Prop :=
  let reload := reloadSample base w s empty source services
  let loaded := reload.execute environment R state
  let raw := CInputRef.storage (checkedOffset base w s empty).toCStorageRef
  let windows := resample base w s positive empty source services
  RecordPayoffMass loaded (fun entry => entry.1.read raw)
      (Factory.Prepared.calibratedPayoff witness) ≤
    (windows.execute environment R loaded).effectWeight
      (fun entry => sparseRecoveryEffect secret.secret (checkedResult base w s empty) entry.1)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
