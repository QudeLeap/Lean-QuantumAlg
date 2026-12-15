/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Window

/-! # Gate coordinates and duration of both actual measured schedules -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit ClassicalAlgorithms.Modular
open Query.Sparse.Source Sampling Sampling.Recovery

noncomputable section

private def withReadout (bits w : Nat) (cost : Nat → Nat → Nat) : Nat :=
  bits + bits + (queryTotal bits w cost + 2 * (bits.choose 2 + 2 * bits))

def Rates.roundGates (r : Rates) (w s : Nat) (c : AlgorithmGate.Coordinate) : Nat :=
  let price := fun h l => r.gateLimit w h l c
  match c with
  | .singleQubit => withReadout (s + 4) w price
  | .toffoli | .cnot => queryTotal (s + 4) w price

def Rates.roundTime (r : Rates) (w s : Nat) : Nat :=
  withReadout (s + 4) w (r.timeLimit w)

private lemma gate_sum (r : Rates) (w s : Nat) (c : AlgorithmGate.Coordinate) :
    ((schedule (s + 4)).map (fun i => r.windowGates w (i.queryHighRemaining w)
      (i.queryLowWidth w) i.start c)).sum = r.roundGates w s c := by
  cases c with
  | singleQubit =>
    exact schedule_reset_query_inverse_sum (s + 4) w (fun h l => r.gateLimit w h l .singleQubit)
  | toffoli =>
    simp only [Rates.windowGates, singleGateLimit, Nat.zero_add, Nat.add_zero]
    exact schedule_query_sum (s + 4) w (fun h l => r.gateLimit w h l .toffoli)
  | cnot =>
    simp only [Rates.windowGates, singleGateLimit, Nat.zero_add, Nat.add_zero]
    exact schedule_query_sum (s + 4) w (fun h l => r.gateLimit w h l .cnot)

private lemma empty_bound (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel) :
    Bounded (Circuit.id (model := StoredWordInput.model services) (allowAllocation := true) ctx)
      (fun _ => 0) 0 :=
  Bounded.mk (fun c _ => (ResourcePool.count_zero (scopedGateEvent services c)).le)
    (fun path => (Circuit.quantumTime_id (model := StoredWordInput.model services)
      (allowAllocation := true) ctx path).le)

private lemma sequence {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {n : Nat}
    (code : WindowIndex n → Circuit (StoredWordInput.model services) ctx ctx)
    (g : WindowIndex n → Charge) (t : WindowIndex n → Nat)
    (each : ∀ i, Bounded (code i) (g i) (t i)) (indices : List (WindowIndex n)) :
    Bounded (sequenceCode code indices) (fun c => (indices.map fun i => g i c).sum)
      (indices.map t).sum := by
  induction indices with
  | nil =>
    simp only [sequenceCode, List.map_nil, List.sum_nil]
    exact empty_bound ctx services
  | cons head rest ih =>
    simp only [sequenceCode, List.map_cons, List.sum_cons]
    exact (each head).seq ih

variable {w : Nat} {p : Arithmetic.Sparse.Parameters} {r : Rates}
  (ok : Certified p w r) (spec : ModulusSpec w)
  (base : RuntimeCtx .quantum) (s : Nat) (empty : base.quantumWires = [])
  (within : Arithmetic.Sparse.width p ≤ w) (odd : Arithmetic.Sparse.modulus p % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus p) (services : ClassicalOracleModel)

private lemma clock_sum (r : Rates) (w s : Nat) :
    ((schedule (s + 4)).map fun i => r.windowTime w (i.queryHighRemaining w)
      (i.queryLowWidth w) i.start).sum = r.roundTime w s :=
  schedule_reset_query_inverse_sum (s + 4) w (r.timeLimit w)

lemma Bounded.change_limits {services : ClassicalOracleModel} {pre post : RuntimeCtx .quantum}
    {circuit : Circuit (StoredWordInput.model services) pre post} {a b : Charge} {t u : Nat}
    (h : Bounded circuit a t) (hg : ∀ c, a c = b c) (ht : t = u) :
    Bounded circuit b u := by
  rw [← funext hg, ← ht]
  exact h

private lemma round_bound {ctx : RuntimeCtx .quantum}
    (code : WindowIndex (s + 4) → Circuit (StoredWordInput.model services) ctx ctx)
    (each : ∀ i, Bounded (code i)
      (r.windowGates w (i.queryHighRemaining w) (i.queryLowWidth w) i.start)
      (r.windowTime w (i.queryHighRemaining w) (i.queryLowWidth w) i.start)) :
    Bounded (sequenceCode code (schedule (s + 4))) (r.roundGates w s) (r.roundTime w s) := by
  have all := sequence code (fun i => r.windowGates w (i.queryHighRemaining w)
    (i.queryLowWidth w) i.start) (fun i => r.windowTime w (i.queryHighRemaining w)
      (i.queryLowWidth w) i.start) each (schedule (s + 4))
  exact all.change_limits (gate_sum r w s) (clock_sum r w s)

include ok spec

lemma first_windows :
    Bounded (scopedMeasuredWindows base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within)) (r.roundGates w s) (r.roundTime w s) :=
  round_bound s services _ (first_step ok spec base s empty within odd nontrivial services)

lemma later_windows :
    Bounded (scopedLaterWindows base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within)) (r.roundGates w s) (r.roundTime w s) :=
  round_bound s services _ (later_step ok spec base s empty within odd nontrivial services)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
