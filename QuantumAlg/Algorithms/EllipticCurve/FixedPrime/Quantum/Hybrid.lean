/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Retry
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Arithmetic
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Run
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Events

/-! # Gate and time bounds for the order decision, the complete scan and the measured branch -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime

open Execution EncodedBit ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window Point.Window.Cost
open Query.Sparse.Source Sampling.Recovery

noncomputable section

private lemma branch {ctx post : RuntimeCtx .quantum} (flag : CInputRef ctx .bit)
    {yes no : Circuit model ctx post} {gates : Charge} {time : Nat}
    (left : Bounded yes (fun _ => 0) 0) (right : Bounded no gates time) :
    Bounded (.ifBit flag yes no) gates time := by
  constructor
  · intro c path
    change yes.Path ⊕ no.Path at path
    cases path with
    | inl small => exact (left.count c small).trans (Nat.zero_le _)
    | inr large => exact right.count c large
  · intro path
    change yes.Path ⊕ no.Path at path
    cases path with
    | inl small => exact (left.clock small).trans (Nat.zero_le _)
    | inr large => exact right.clock large

private lemma scanned (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = []) :
    Bounded (scanTail base w s empty .empty) (fun _ => 0) 0 := by
  constructor
  · intro c path
    have bound := ResourcePool.le_iff_count.mp (scan_tail_pool base w s empty .empty path)
      (scopedGateEvent .empty c)
    simpa [scanTailBudget, ResourcePool.count_scale, SmallOrder.Output.transferEnvelope,
      SmallOrder.Output.unpackEvent, SmallOrder.Output.packEvent, scopedGateEvent] using bound
  · exact fun path => (scan_tail_time base w s empty .empty path).le

variable (F : Field) (s : Nat)

/-- Price arithmetic from the public prime and the capacity, independently of the run. -/
def fieldRates : Rates := rates (fieldKernel F) F.within

def gates : Nat → Charge
  | 0 => fun _ => 0
  | later + 1 => (fieldRates F).totalGates F.w s later

def quantumTime : Nat → Nat
  | 0 => 0
  | later + 1 => (fieldRates F).totalTime F.w s later

private lemma large_cost (later : Nat) :
    Bounded (measuredTail (pre F s) F.w s (FixedPrime.empty F s) F.params F.within
      F.odd F.nontrivial .empty (Reflection.Sparse.fastProgram F.params F.within)
      (source F s) later) (gates F s (later + 1)) (quantumTime F s (later + 1)) := by
  let spec : ModulusSpec F.w := ⟨F.p, F.prime.two_le, F.fits.le⟩
  have valid : Certified F.params F.w (fieldRates F) :=
    certified (fieldKernel F) F.within rfl (fieldKernel_valid F)
  exact measured_bound valid spec (pre F s) s (FixedPrime.empty F s) F.within F.odd
    F.nontrivial .empty (source F s) later

lemma native_bounds (rounds : Nat) :
    Bounded (run F s rounds).code (gates F s rounds) (quantumTime F s rounds) := by
  cases rounds with
  | zero =>
    exact Bounded.mk (fun _ _ => Nat.le_refl 0) (fun _ => Nat.le_refl 0)
  | succ later =>
    have start := classical_bound (preparation_prefix_no_nonclassical (pre F s) F.w s
      (SmallOrder.Preparation.windowBaseCount s) .empty (source F s))
    have small := scanned (pre F s) F.w s (FixedPrime.empty F s)
    have both := branch (scanFlag (pre F s) F.w s) small (large_cost F s later)
    exact (start.seq both).change_limits (fun _ => Nat.zero_add _) (Nat.zero_add _)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime
