/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module


import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Classical
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Restoration
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Schedule
import all QuantumAlg.Core.Execution.Restart.QuantumTime
import all QuantumAlg.Core.Execution.Restart.ResourceCount
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program

/-! # Quantitative bounds on the checked opening, paid retries and unconditional cleanup -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Boundary
open Execution EncodedBit ClassicalRoutines.EllipticCurve ClassicalAlgorithms.Modular
open Query.Sparse.Source Sampling Sampling.Recovery

noncomputable section

attribute [local irreducible] Circuit.resourcePool Circuit.quantumTime Circuit.Path

lemma of_native {services : ClassicalOracleModel} {a b : RuntimeCtx .quantum}
    {code : Circuit (StoredWordInput.model services) a b} {gates : Charge} {time : Nat}
    (hg : ∀ c, NativeGateBound c code (gates c)) (ht : NativeTimeBound code time) :
    Bounded code gates time :=
  Bounded.mk (fun c path => hg c path) (fun path => ht path)

lemma classical_bound {services : ClassicalOracleModel} {a b : RuntimeCtx .quantum}
    {code : Circuit (StoredWordInput.model services) a b} (only : NoNonclassicalEvents code) :
    Bounded code (fun _ => 0) 0 :=
  of_native (nonclassical_zero_gate code only) (fun path =>
    (nonclassical_zero_time code only path).le)

private lemma initial {base : RuntimeCtx .quantum} {w s : Nat} (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape w s)) :
    Bounded (Factory.Prepared.code base w s (SmallOrder.Preparation.windowBaseCount s)
      empty services input) (singleGateLimit (w + w)) 1 :=
  of_native (actual_prepared_gate_bound base w s _ empty services input)
    (actual_prepared_time_bound base w s _ empty services input)

private lemma restart {base : RuntimeCtx .quantum} {w s : Nat} (empty : base.quantumWires = [])
    (services : ClassicalOracleModel) (input : CInputRef base (Input.shape w s)) :
    Bounded (retryLoad base w s empty services input)
      (singleGateLimit ((encoding w).width + (w + w))) ((encoding w).width + 1) := by
  have h := actual_retry_load_bounds base w s empty services input
  have n := retry_systemCount base w s empty
  exact (of_native h.1 h.2).change_limits
    (fun c => congrArg (fun k => singleGateLimit (k + (w + w)) c) n) (congrArg (· + 1) n)

variable {w : Nat} {p : Arithmetic.Sparse.Parameters} {r : Rates}
  (ok : Certified p w r) (spec : ModulusSpec w)
  (base : RuntimeCtx .quantum) (s : Nat) (empty : base.quantumWires = [])
  (within : Arithmetic.Sparse.width p ≤ w) (odd : Arithmetic.Sparse.modulus p % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus p) (services : ClassicalOracleModel)
  (input : CInputRef base (Input.shape w s))

def Rates.firstGates (r : Rates) (w s : Nat) (c : AlgorithmGate.Coordinate) :=
  singleGateLimit (w + w) c + r.roundGates w s c

def Rates.laterGates (r : Rates) (w s : Nat) (c : AlgorithmGate.Coordinate) :=
  singleGateLimit ((encoding w).width + (w + w)) c + r.roundGates w s c

include ok spec in
private lemma reserved :
    Bounded (scopedMeasuredContinuation base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within)) (r.roundGates w s) (r.roundTime w s) := by
  have reserve := classical_bound (retained_allocation_no_nonclassical
    (ctx := chronologicalPreparedContext base w s empty) services 2 (2 * (s + 4) + 1))
  have windows := first_windows ok spec base s empty within odd nontrivial services
  exact (reserve.seq windows).change_limits (fun _ => Nat.zero_add _) (Nat.zero_add _)

include ok spec in
private lemma opening_from {ctx : RuntimeCtx .quantum}
    {prepare : Circuit (StoredWordInput.model services) ctx
      (chronologicalPreparedContext base w s empty)}
    (loaded : Bounded prepare (singleGateLimit (w + w)) 1) :
    let windows := scopedMeasuredContinuation base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within)
    let verify := scopedFirstVerifier base w s empty services input
    Bounded ((prepare.seq windows).seq verify) (r.firstGates w s) (1 + r.roundTime w s) := by
  have body := reserved ok spec base s empty within odd nontrivial services
  have verify := classical_bound (first_verifier_no_nonclassical base w s empty services input)
  exact ((loaded.seq body).seq verify).change_limits
    (fun _ => Nat.add_zero _) (Nat.add_zero _)

include ok spec in
private lemma pending :
    Bounded (scopedPaidRetry base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within) input) (r.laterGates w s)
      ((encoding w).width + 1 + r.roundTime w s) := by
  have windows := later_windows ok spec base s empty within odd nontrivial services
  have verify := classical_bound (later_verifier_no_nonclassical base w s empty services input)
  have body := (windows.seq verify).change_limits (b := r.roundGates w s) (u := r.roundTime w s)
    (fun _ => Nat.add_zero _) (Nat.add_zero _)
  exact (restart empty services input).seq body

private def terminal (capacity : Nat) :=
  let reset := fullBankReset (Factory.Prepared.layout capacity)
    (retryPhysicalWires base capacity s empty) (retryResetResult base capacity s empty) services
  reset.seq (packCheckedOutput services (retryVerification base capacity s empty))

private lemma terminal_bound (capacity : Nat) :
    Bounded (terminal base s empty services capacity)
      (singleGateLimit (encoding capacity).width) (encoding capacity).width := by
  let physical := Factory.Prepared.layout capacity
  let same := retryPhysicalWires base capacity s empty
  let out := retryResetResult base capacity s empty
  have reset := of_native
    (gates := singleGateLimit (RetryContext base capacity s empty).systemCount)
    (full_reset_gate_bound physical same out services)
    (full_reset_time_bound physical same out services)
  have pack := classical_bound (checked_pack_no_nonclassical services
    (retryVerification base capacity s empty))
  have width := retry_systemCount base capacity s empty
  exact (reset.seq pack).change_limits
    (fun c => (Nat.add_zero _).trans (congrArg (singleGateLimit · c) width))
    ((Nat.add_zero _).trans width)

def Rates.totalGates (r : Rates) (w s later : Nat) (c : AlgorithmGate.Coordinate) : Nat :=
  (r.firstGates w s c + later * r.laterGates w s c) + singleGateLimit (encoding w).width c

private def totalDuration (t n later : Nat) : Nat :=
  ((1 + t) + later * (n + 1 + t)) + n

def Rates.totalTime (r : Rates) (w s later : Nat) : Nat :=
  totalDuration (r.roundTime w s) (encoding w).width later

private lemma iterations {services : ClassicalOracleModel} {live : RuntimeCtx .quantum}
    {step : Circuit (StoredWordInput.model services) live live} {b : Charge} {u : Nat}
    (accepted : CInputRef live .bit) (later : Nat) (retry : Bounded step b u) :
    Bounded (Circuit.repeatPending (model := StoredWordInput.model services) accepted step later)
      (fun c => later * b c) (later * u) := by
  let branch := Circuit.ifBit accepted (Circuit.id (model := StoredWordInput.model services)
    (allowAllocation := true) live) step
  apply of_native
  · intro c
    let e := scopedGateEvent services c
    exact Circuit.repeated_count_le e branch (b c)
      (Circuit.retry_ifBit_count_le accepted step e (b c) (retry.count c)) later
  · exact Circuit.repeated_quantumTime_le branch u
      (Circuit.pending_quantumTime_le accepted step u retry.clock) later

include ok spec in
/-- The price of every pending attempt is paid even on a worst-case path.
    The terminal reset and packing happen once. -/
lemma positive (later : Nat) :
    Bounded (scopedRetryRun base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within) input (later + 1)).code
      (r.totalGates w s later) (r.totalTime w s later) :=
  ((opening_from ok spec base s empty within odd nontrivial services input
      (initial empty services input)).seq (iterations (retryAccepted base w s empty) later
      (pending ok spec base s empty within odd nontrivial services input))).seq
    (terminal_bound base s empty services w)

include ok spec in
lemma measured_bound (later : Nat) :
    Bounded (measuredTail base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within) input later)
      (r.totalGates w s later) (r.totalTime w s later) := by
  let n := SmallOrder.Preparation.windowBaseCount s
  have loaded := of_native (gates := singleGateLimit (w + w))
    (preparation_load_gate_bound base w s n empty services)
    (preparation_load_time_bound base w s n empty services)
  have first := (opening_from ok spec base s empty within odd nontrivial services input loaded)
  have paid := (pending ok spec base s empty within odd nontrivial services input)
  exact (first.seq (iterations (retryAccepted base w s empty) later paid)).seq
    (terminal_bound base s empty services w)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
