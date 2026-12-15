/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Scan
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Initial
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built

/-! # Preserving the scan result under arbitrary bank preparation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve PreparedReset
open Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

private lemma carry_checked_small
    {before prepared : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (w scalarWidth : Nat)
    (environment : (StoredWordInput.model services).Environment)
    (code : Circuit (StoredWordInput.model services) before prepared)
    (transport : ClassicalWorkspace.Transport before prepared)
    (result : CInputRef before (retryOutputShape scalarWidth))
    (bank : carriesRead environment code result (transport.liftInput result)) :
    let actual := checkedSmallTail w scalarWidth code transport result
    let output := retryOutputRef (retainedAttempts prepared w scalarWidth) scalarWidth
    carriesRead environment actual result (.storage output.toCStorageRef) := by
  intro actual output
  let live := retainedAttempts prepared w scalarWidth
  let count := 2 * (scalarWidth + 4) + 1
  let retained := retainedResults prepared scalarWidth
  let reserve := MeasurementCells.allocate (model := StoredWordInput.model services)
    prepared 2 count
  let checks := RetainedCells.allocate (model := StoredWordInput.model services) retained
    (verificationShapes w scalarWidth)
  let first := transport.liftInput result
  let saved := MeasurementCells.liftInput 2 first count
  let checked := (verificationTransport retained w scalarWidth).liftInput saved
  let read := checked.underRetained live.canonicalFreshKey (retryOutputShape scalarWidth)
    live.canonicalFreshKey_fresh
  have cells : carriesRead environment reserve first saved := by
    intro R H _ state claim supported
    exact allocate_preserves_read_support services environment count first claim state supported
  have verify : carriesRead environment checks saved checked := by
    intro R H _ state claim supported
    exact reserve_input_support (verificationShapes w scalarWidth) environment state
      saved claim supported
  let retain := retainRetryOutput services live scalarWidth
  let copy := SmallOrder.Output.transfer (model := StoredWordInput.model services) read output
  have retainStep : carriesRead environment retain checked read := by
    intro R H _ state claim supported
    exact carry_retain (environment := environment) (retryOutputShape scalarWidth)
      checked state claim supported
  have copyStep : carriesRead environment copy read (.storage output.toCStorageRef) := by
    intro R H _ state claim supported
    exact carry_transfer (environment := environment) read output state claim supported
  intro R H _ state claim supported
  exact carriesRead.seq (carriesRead.seq
    (carriesRead.seq (carriesRead.seq bank cells) verify) retainStep) copyStep
    state claim supported

private lemma scan_tail_carries_result (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil)
    {services : ClassicalOracleModel} (environment : (StoredWordInput.model services).Environment) :
    carriesRead environment (scanTail base capacity scalarWidth empty services)
      (scanOutput base capacity scalarWidth)
      (.storage (finalCell base capacity scalarWidth empty).toCStorageRef) := by
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := scanBank base capacity scalarWidth empty services
  let lift := Factory.Prepared.transport base capacity scalarWidth rows empty
  let result := scanOutput base capacity scalarWidth
  intro R H _ state claim supported
  exact carry_checked_small capacity scalarWidth environment bank lift result
    (fun state claim => carry_scan_bank base capacity scalarWidth empty environment result
      state claim) state claim supported

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
