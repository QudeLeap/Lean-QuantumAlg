/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped.Window.Schedule
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped.Window
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Query.Six.Scoped.Window.Table
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Load.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Load.Execution
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Source.Index
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Fields
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Point.Runtime

/-! # Checked retry windows with a runtime field modulus -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables.Query

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Arithmetic.Point.Window.Sampling Arithmetic.Point.Window.Sampling.Recovery
open Arithmetic.Point.Window.Query.Sparse.Source

private def reloadPositions {ctx : RuntimeCtx .quantum} {w n : Nat}
    (bank : RuntimeWindowBank ctx w n) : Fin (Nat.add w w) ↪ Fin bank.bank.count :=
  let layout := (Initialization.windowLayout w).toQuantum
  let corresponding := positionsOfEqualWires layout bank.bank.layout bank.sameBank
  let word := Window.Initialization.Fields.word (Nat.le_succ w)
  ⟨fun i => corresponding (word.bit i).wire, corresponding.injective.comp
    (Window.Initialization.Fields.word_distinct (Nat.le_succ w))⟩

private lemma reload_wires {ctx : RuntimeCtx .quantum} {w n : Nat}
    (bank : RuntimeWindowBank ctx w n) (i : Fin (Nat.add w w)) :
    let layout := (QubitLayout.canonical (prefixEncoding w).width).toQuantum
    let word := Window.Initialization.Fields.prefixedWord (Nat.le_succ w)
      (RuntimeWorkspace.encoding w)
    layout.wire (word.bit i).wire = bank.bank.layout.wire (reloadPositions bank i) :=
  (wireAtCorrespondingPosition (Initialization.windowLayout w).toQuantum bank.bank.layout
    bank.sameBank ((Window.Initialization.Fields.word (Nat.le_succ w)).bit i).wire).symm

/-- One fresh sample, one reset of the complete runtime bank, two coordinate loads. -/
private def checkedReload {ctx : RuntimeCtx .quantum} {w n scalarWidth : Nat}
    (bank : RuntimeWindowBank ctx w n) (source : CInputRef ctx (Input.shape w scalarWidth))
    (raw : CWriteRef ctx (PointEquality.RawPointShape w)) (scratch : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) :
    Circuit (StoredWordInput.model services) ctx ctx :=
  let physical := QubitLayout.canonical (prefixEncoding w).width
  let draw := OffsetPoint.Runtime.into (model := StoredWordInput.model services) source raw
  let reset := fullBankReset physical bank.same scratch services
  let load := Gate.ClassicalMask.WordPair.code (ctx := ctx) (width := w)
    bank.bank physical
    (Window.Initialization.Fields.prefixedWord (Nat.le_succ w) (RuntimeWorkspace.encoding w))
    (reloadPositions bank) (reload_wires bank) (@restartX ctx w raw) (@restartY ctx w raw)
    services
  draw.seq (reset.seq load)

variable (base : RuntimeCtx .quantum) (w scalarWidth : Nat) (positive : 0 < w)
  (empty : base.quantumWires = [])
  (services : ClassicalOracleModel) (input : CInputRef base (Input.shape w scalarWidth))

private def checkedFirstWindow (index : WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (ScheduledContext base w scalarWidth empty)
      (ScheduledContext base w scalarWidth empty) :=
  let bank := runtimePreparedBank base w scalarWidth (rows scalarWidth) empty input
  let row := Window.Source.originalWindowTableRow (scalarWidth := scalarWidth) index
  scopedRuntimeWindowAtIndex bank positive services row index

private def checkedRetryWindow (index : WindowIndex (scalarWidth + 4)) :
    Circuit (StoredWordInput.model services) (CheckedContext base w scalarWidth empty)
      (CheckedContext base w scalarWidth empty) :=
  let bank := checkedBank base w scalarWidth empty input
  let row := Window.Source.originalWindowTableRow (scalarWidth := scalarWidth) index
  let ports := runtimeReadoutPorts bank index.stream index.start (index.queryAddressBound w)
    (scheduled_window_within index w) (checkedResult base w scalarWidth empty)
    (checked_results_distinct base w scalarWidth empty)
  let paid := scopedRuntimeWindowBankCode bank services row index.stream
    (index.queryHighRemaining w) (index.queryLowWidth w) (index.queryAddressBound w)
    (index.queryUnary_fits w positive)
  resetAndReadRuntimeWindow services ports (checkedReset base w scalarWidth empty) paid

private def runtimeFirstVerified :
    Circuit (StoredWordInput.model services) base (CheckedContext base w scalarWidth empty) :=
  checkedOpening
    (Load.withCoordinates base w scalarWidth (rows scalarWidth) empty services input)
    (originalInput base w scalarWidth (rows scalarWidth) empty input)
    (checkedFirstWindow base w scalarWidth positive empty services input)

private def runtimePaidRetry :
    Circuit (StoredWordInput.model services) (CheckedContext base w scalarWidth empty)
      (CheckedContext base w scalarWidth empty) :=
  let borrowed := checkedBorrowed base w scalarWidth empty input
  let bank := checkedBank base w scalarWidth empty input
  let reload := checkedReload bank borrowed (checkedOffset base w scalarWidth empty)
    (checkedReset base w scalarWidth empty) services
  checkedPending reload borrowed (checkedRetryWindow base w scalarWidth positive empty services
    input) (checkedResult base w scalarWidth empty) (checkedPorts base w scalarWidth empty)

private def runtimePositiveRetry (later : Nat) :
    AlgorithmRun (StoredWordInput.model services) base
      (retryOutputContext (CheckedContext base w scalarWidth empty) scalarWidth)
      (retryOutputShape scalarWidth) :=
  checkedPositive
    (runtimeFirstVerified base w scalarWidth positive empty services input)
    (runtimePaidRetry base w scalarWidth positive empty services input)
    (QubitLayout.canonical (prefixEncoding w).width)
    (checkedBank base w scalarWidth empty input).same
    (checkedReset base w scalarWidth empty)
    (checkedPorts base w scalarWidth empty) later

end

end Factory.Prepared.Tables.Query
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
