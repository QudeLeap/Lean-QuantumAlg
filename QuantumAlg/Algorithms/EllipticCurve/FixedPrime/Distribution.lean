/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Contract
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Distribution
import all QuantumAlg.Core.Execution.Borrowed.Support

/-! # The paid order test, the measured distribution and the original scalar event -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Query.Sparse.Source Query.Sparse.Source.PreparedReset Sampling.Recovery

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype

variable (F : Field) (s : Nat) (env : model.Environment)
  {R : Register} (input : OracleInput .empty (pre F s) R) (witness : Input.Witness F.w s)

lemma admitted (valid : domain F s witness input.caller.localState) :
    PositiveReadDomain (State.skip input.state) (source F s) (Input.valid witness) := by
  rintro ⟨store, hidden, ⟨⟩⟩ live
  exact valid.2 store (input.caller_local_mass_pos_of_joint (store, hidden)
    ((State.skip_block_mass_pos_iff input.state store hidden).mp live))

lemma read_modulus (valid : domain F s witness input.caller.localState)
    (store : Store (pre F s)) (live : 0 < (input.caller.localState.block store).mass) :
    (Input.Value.modulus (store.read (source F s))).toNat = F.p :=
  (Input.valid_modulus witness (valid.2 store live)).trans valid.1

def law (rounds : Nat) := (run F s rounds).outputDistribution env input

lemma zero_law : law F s env input 0 = PMF.pure .optionNone :=
  emptyRetryRun_distribution .empty (pre F s) s env input

lemma calibrated_zero_law {target : ℝ} (large : 1 ≤ target) :
    law F s env input (window_retry_count target) = PMF.pure .optionNone := by
  rw [window_retry_count_zero large]
  exact zero_law F s env input

variable (valid : domain F s witness input.caller.localState)

include valid in
lemma scan_support (small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s)
    (later : Nat) :
    ∀ value ∈ (law F s env input (later + 1)).support, solves_window_input witness value :=
  hybrid_small_support (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
    (Reflection.Sparse.fastProgram F.params F.within) env (source F s) witness input
    (admitted F s input witness valid) small later (solves_window_input witness)
    (fun _ solved => solved)

/-- The distribution after the large-order decision uses the actual measured program. -/
def measuredLaw (later : Nat) :=
  (scopedRetryRun (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial .empty
    (Reflection.Sparse.fastProgram F.params F.within) (source F s) (later + 1)).outputDistribution
    env input

include valid in
lemma large_law (large : FirstWindowLargeOrder witness) (later : Nat) :
    law F s env input (later + 1) = measuredLaw F s env input later :=
  hybrid_large_law (pre F s) F.w s (empty F s) F.params F.within F.odd F.nontrivial
    (Reflection.Sparse.fastProgram F.params F.within) env (source F s) witness input
    (admitted F s input witness valid) large later

private lemma verified_scan {w s : Nat} (data : Input.Witness w s)
    (μ : PMF (retryOutputShape s).Value) (bound : ENNReal)
    (solved : ∀ value ∈ μ.support, solves_window_input data value) :
    (∀ value ∈ μ.support, CertifiedRetryOutput data value) ∧ μ .optionNone ≤ bound := by
  constructor
  · intro value live
    have result := solved value live
    cases value with
    | optionNone => trivial
    | optionSome word => exact result
  · have absent : CShape.Value.optionNone ∉ μ.support := fun live => solved _ live
    exact ((PMF.apply_eq_zero_iff μ _).mpr absent).le.trans zero_le

include valid in
/-- The small-order branch has no misses. Every positive measured attempt is verified. -/
lemma checked_law (later : Nat) (bound : ENNReal)
    (measured : FirstWindowLargeOrder witness →
      (∀ value ∈ (measuredLaw F s env input later).support, CertifiedRetryOutput witness value) ∧
      measuredLaw F s env input later .optionNone ≤ bound) :
    let observed := law F s env input (later + 1)
    (∀ value ∈ observed.support, CertifiedRetryOutput witness value) ∧
      observed .optionNone ≤ bound := by
  by_cases small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s
  · exact verified_scan witness _ bound (scan_support F s env input witness valid small later)
  exact (large_law F s env input witness valid small later).symm ▸ measured small

lemma success_of_law (rounds : Nat) (bound : ENNReal)
    (verified : ∀ value ∈ (law F s env input rounds).support, CertifiedRetryOutput witness value)
    (miss : law F s env input rounds .optionNone ≤ bound) :
    1 - bound ≤ ((run F s rounds).relationalDistribution env input).toOuterMeasure
      {pair | solves_window_input witness pair.2} :=
  ((tsub_le_tsub_left miss 1).trans_eq
    (certified_output_probability witness _ verified).symm).trans_eq
      (solved_projection _ s witness (run F s rounds) env input).symm

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
