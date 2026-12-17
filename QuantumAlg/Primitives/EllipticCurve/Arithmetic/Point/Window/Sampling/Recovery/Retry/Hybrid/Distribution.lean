/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Carry

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Certified

/-! # The stored switch preserves the measured law or returns a certified scan scalar -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve PreparedReset
open Sampling Sampling.Recovery

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params)) {services : ClassicalOracleModel}
  (reflection : WindowReflection capacity)
  (environment : (StoredWordInput.model services).Environment)
  (source : CInputRef base (Input.shape capacity scalarWidth))
  (witness : Input.Witness capacity scalarWidth)
  {R : Register} (input : OracleInput services base R)

private abbrev hybridRead :=
  CInputRef.storage (finalCell base capacity scalarWidth empty).toCStorageRef

private lemma hybrid_empty_law :
    (hybridRun base capacity scalarWidth empty params within odd nontrivial
      services reflection source 0).outputDistribution environment input = PMF.pure .optionNone :=
  emptyRetryRun_distribution services base scalarWidth environment input

/-- On the large-order input domain the complete measured output law is unchanged. -/
private lemma hybrid_large_law
    (legal : PositiveReadDomain (State.skip input.state) source (Input.valid witness))
    (large : FirstWindowLargeOrder witness) (later : Nat) :
    (hybridRun base capacity scalarWidth empty params within odd nontrivial services
      reflection source
      (later + 1)).outputDistribution environment input =
      (scopedRetryRun base capacity scalarWidth empty params within odd nontrivial services
      reflection source
        (later + 1)).outputDistribution environment input := by
  let first := testedOrder base capacity scalarWidth services source
  let flag := scanFlag base capacity scalarWidth
  let scanned := scanTail base capacity scalarWidth empty services
  let measured := measuredTail base capacity scalarWidth empty params within odd nontrivial
    services reflection source later
  let output := hybridRead base capacity scalarWidth empty
  have decision := large_order_flag base capacity scalarWidth environment source witness
    (State.skip input.state) legal large
  refine (supported_branch_output first flag scanned measured output environment input
    false decision).trans ?_
  let rows := SmallOrder.Preparation.windowBaseCount scalarWidth
  let load := Factory.Prepared.prepareAndLoad base capacity scalarWidth rows empty services
  let windows := scopedMeasuredContinuation base capacity scalarWidth empty params within odd
    nontrivial services reflection
  let check := verifyRetainedOutcomes services
    (originalRetainedRead base capacity scalarWidth empty source)
    (roundResults base capacity scalarWidth empty)
  let retry := Circuit.forRange later (fun _ =>
    scopedLaterRound base capacity scalarWidth empty params within odd nontrivial services
      reflection source)
  let finish := actualRetryTail base capacity scalarWidth empty (services := services)
  exact measured_output_prefix first load windows check retry finish output environment input

private lemma hybrid_small_support
    (legal : PositiveReadDomain (State.skip input.state) source (Input.valid witness))
    (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    (later : Nat) (claim : (retryOutputShape scalarWidth).Value → Prop)
    (solves : ∀ word : CShape.Value (.unsignedWord (scalarWidth + 4)),
      CertifiedScalar witness word.toNat → claim (.optionSome word)) :
    let run := hybridRun base capacity scalarWidth empty params within odd nontrivial services
      reflection source (later + 1)
    ∀ value ∈ (run.outputDistribution environment input).support, claim value := by
  let scanned := scanTail base capacity scalarWidth empty services
  let measured := measuredTail base capacity scalarWidth empty params within odd nontrivial
    services reflection source later
  let output := hybridRead base capacity scalarWidth empty
  exact certified_scan_support environment source witness input legal small scanned measured
    output (scan_tail_carries_result base capacity scalarWidth empty environment) claim solves

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
