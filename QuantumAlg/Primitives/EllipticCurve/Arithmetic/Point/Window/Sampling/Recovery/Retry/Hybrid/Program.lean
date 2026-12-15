/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Driver.Small

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Bank
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output.Probability
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Output
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Round
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.VerificationFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Code
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Program
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer

/-! # One order decision for the bounded scan and the actual measured retries -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open Sampling Sampling.Recovery

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (reflection : WindowReflection capacity)
  (source : CInputRef base (Input.shape capacity scalarWidth))

private abbrev scanContext :=
  Factory.Prepared.classicalCtx base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth)

private abbrev testedOrder :=
  SmallOrder.Preparation.code (model := StoredWordInput.model services)
    (SmallOrder.Preparation.windowBaseCount scalarWidth) source

private abbrev scanFlag :=
  SmallOrder.Preparation.flagRead base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth)

private abbrev scanOutput :=
  SmallOrder.Preparation.resultRead base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth)

private abbrev finalContext :=
  retryOutputContext (RetryContext base capacity scalarWidth empty) scalarWidth

private abbrev finalCell :=
  retryOutputRef (RetryContext base capacity scalarWidth empty) scalarWidth

private def scanBank :
    Circuit (StoredWordInput.model services) (scanContext base capacity scalarWidth)
      (chronologicalPreparedContext base capacity scalarWidth empty) :=
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let ctx := scanContext base capacity scalarWidth
  .prepareZero ctx (Factory.Prepared.bankKey base capacity scalarWidth rows)
    (Factory.Prepared.layout capacity).toQuantum ctx.canonicalFreshKey_fresh
    (Factory.Prepared.bank_disjoint base capacity scalarWidth rows empty)

/-- The scan result survives all fresh allocations. No offset or window is sampled here. -/
private def scanTail :
    Circuit (StoredWordInput.model services) (scanContext base capacity scalarWidth)
      (finalContext base capacity scalarWidth empty) :=
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let bank := scanBank base capacity scalarWidth empty services
  let lift := Factory.Prepared.transport base capacity scalarWidth rows empty
  let result := scanOutput base capacity scalarWidth
  checkedSmallTail capacity scalarWidth bank lift result

/-- Exactly the positive retry run after its existing classical preparation. -/
private def measuredTail (later : Nat) :
    Circuit (StoredWordInput.model services) (scanContext base capacity scalarWidth)
      (finalContext base capacity scalarWidth empty) :=
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let load := Factory.Prepared.prepareAndLoad base capacity scalarWidth rows empty services
  let windows := scopedMeasuredContinuation base capacity scalarWidth empty params within odd
    nontrivial services reflection
  let verify := verifyRetainedOutcomes services
    (originalRetainedRead base capacity scalarWidth empty source)
    (roundResults base capacity scalarWidth empty)
  let retry := Circuit.forRange later (fun _ =>
    scopedLaterRound base capacity scalarWidth empty params within odd nontrivial services
      reflection source)
  let finish := actualRetryTail base capacity scalarWidth empty (services := services)
  (((load.seq windows).seq verify).seq retry).seq finish

/-- A true stored flag selects the bounded scan output. A false flag enters the loaded bank. -/
private def hybridPositiveRun (later : Nat) :
    AlgorithmRun (StoredWordInput.model services) base
      (finalContext base capacity scalarWidth empty) (retryOutputShape scalarWidth) :=
  let tested := testedOrder base capacity scalarWidth services source
  let flag := scanFlag base capacity scalarWidth
  let small := scanTail base capacity scalarWidth empty services
  let large := measuredTail base capacity scalarWidth empty params within odd nontrivial
    services reflection source later
  let result := finalCell base capacity scalarWidth empty
  ⟨tested.seq (.ifBit flag small large), Output.all _ (.read (.storage result.toCStorageRef))⟩

/-- Zero rounds bypass even the classical order decision. -/
private def hybridRun :
    (count : Nat) → AlgorithmRun (StoredWordInput.model services) base
      (sparseRetryOutputContext base capacity scalarWidth empty count)
      (retryOutputShape scalarWidth)
  | 0 => emptyRetryRun services base scalarWidth
  | later + 1 => hybridPositiveRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source later

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
