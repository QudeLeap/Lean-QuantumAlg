/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Bank
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Readout
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Scoped

/-! # One physical bound for preparation and every retry, including a one-bit tail -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit ClassicalAlgorithms.Modular
open Query.Sparse.Source Query.Sparse.Sequence Sampling Sampling.Recovery
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

structure Bounded {services : ClassicalOracleModel} {pre post : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) pre post) (gates : Charge) (time : Nat) :
    Prop where
  count : ∀ c (path : code.Path),
    ResourcePool.count (scopedGateEvent services c) (code.resourcePool path) ≤ gates c
  clock : ∀ path : code.Path, code.quantumTime path ≤ time

lemma Bounded.seq {services : ClassicalOracleModel} {first mid last : RuntimeCtx .quantum}
    {left : Circuit (StoredWordInput.model services) first mid}
    {right : Circuit (StoredWordInput.model services) mid last}
    {a b : Charge} {t u : Nat} (l : Bounded left a t) (r : Bounded right b u) :
    Bounded (left.seq right) (fun c => a c + b c) (t + u) where
  count c path := (Circuit.resourcePool_count_seq left right
    (scopedGateEvent services c) path).trans_le (Nat.add_le_add (l.count c path.1)
      (r.count c path.2))
  clock path := (Circuit.quantumTime_seq left right path.1 path.2).trans_le
    (Nat.add_le_add (l.clock path.1) (r.clock path.2))

def Rates.windowGates (r : Rates) (w high low start : Nat) (c : AlgorithmGate.Coordinate) :=
  let active := high + low + 1
  singleGateLimit active c +
    (r.gateLimit w high low c + singleGateLimit (inverseCost active start) c)

def Rates.windowTime (r : Rates) (w high low start : Nat) :=
  let active := high + low + 1
  active + (r.timeLimit w high low + inverseCost active start)

variable {w : Nat} {p : Arithmetic.Sparse.Parameters} {r : Rates} (ok : Certified p w r)
  (spec : ModulusSpec w)

attribute [local irreducible] Circuit.resourcePool Circuit.quantumTime ResourcePool.count
  Circuit.Path actualWindowResetCode liftedInverse
  BankScopeProgramData.bankWithScopedQueries

private lemma reset_bound {ctx : RuntimeCtx .quantum} {total n : Nat}
    (ports : Ports ctx total n) (out : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) :
    Bounded (actualWindowResetCode ports out services) (singleGateLimit n) n :=
  Bounded.mk (fun c path => reset_window_gate_le ports out services c path)
    (fun path => reset_window_time_le ports out services path)

private lemma inverse_bound {ctx : RuntimeCtx .quantum} {total n : Nat}
    (ports : Ports ctx total n) (services : ClassicalOracleModel) :
    Bounded (liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports) (singleGateLimit (inverseCost n ports.start))
        (inverseCost n ports.start) :=
  Bounded.mk (fun c path => inverse_window_gate_le ports services c path)
    (fun path => inverse_window_time_le ports services path)

include ok spec

private lemma bank_bound {ctx : RuntimeCtx .quantum} {rows high low : Nat}
    (data : BankScopeProgramData p w rows high low ctx) (services : ClassicalOracleModel) :
    Bounded (data.bankWithScopedQueries services (Reflection.Sparse.fastProgram p data.within))
        (r.gateLimit w high low) (r.timeLimit w high low) :=
  Bounded.mk (fun c path => bank_gate_bound ok data services spec c path)
    (fun path => bank_time_bound ok data services spec path)

private lemma measured {ctx : RuntimeCtx .quantum} {total rows high low : Nat}
    (data : BankScopeProgramData p w rows high low ctx)
    (ports : Ports ctx total (high + low + 1)) (out : CWriteRef ctx (.finite 2))
    (services : ClassicalOracleModel) :
    let reset := actualWindowResetCode ports out services
    let bank := data.bankWithScopedQueries services (Reflection.Sparse.fastProgram p data.within)
    let inverse := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) ports
    Bounded (reset.seq (bank.seq inverse)) (r.windowGates w high low ports.start)
      (r.windowTime w high low ports.start) :=
  (reset_bound ports out services).seq
    ((bank_bound ok spec data services).seq (inverse_bound ports services))

private lemma retained_bound {ctx : RuntimeCtx .quantum} {rows high low : Nat}
    (data : BankScopeProgramData p w rows high low ctx) (n start : Nat)
    (fits : start + (high + low + 1) ≤ n) (services : ClassicalOracleModel) :
    let reset := retainedWindowReset data n start fits services
    let bank := (retainWindowBankData data n).bankWithScopedQueries services
      (Reflection.Sparse.fastProgram p data.within)
    let inverse := liftedInverse (operations := BitWord.model) (services := services)
      (allowAllocation := true) (retainedWindowPorts data n start fits)
    Bounded (reset.seq (bank.seq inverse)) (r.windowGates w high low start)
      (r.windowTime w high low start) :=
  measured ok spec (retainWindowBankData data n) (retainedWindowPorts data n start fits)
    (MeasurementCells.reference ctx 2 (2 * n + 1) 0) services

variable (base : RuntimeCtx .quantum) (s : Nat) (empty : base.quantumWires = [])
  (within : Arithmetic.Sparse.width p ≤ w) (odd : Arithmetic.Sparse.modulus p % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus p) (services : ClassicalOracleModel)

lemma first_step (i : WindowIndex (s + 4)) :
    Bounded (scopedFirstStep base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within) i)
      (r.windowGates w (i.queryHighRemaining w) (i.queryLowWidth w) i.start)
      (r.windowTime w (i.queryHighRemaining w) (i.queryLowWidth w) i.start) :=
  retained_bound ok spec (chronologicalBankProgramData base w s empty p within odd nontrivial i)
    (s + 4) i.start (chronological_window_within i w) services

lemma later_step (i : WindowIndex (s + 4)) :
    Bounded (scopedPaidStep base w s empty p within odd nontrivial services
      (Reflection.Sparse.fastProgram p within) i)
      (r.windowGates w (i.queryHighRemaining w) (i.queryLowWidth w) i.start)
      (r.windowTime w (i.queryHighRemaining w) (i.queryLowWidth w) i.start) :=
  measured ok spec (retryWindowData base w s empty p within odd nontrivial i)
    (retryWindowPorts base w s empty p within odd nontrivial i)
    (retryResetResult base w s empty) services

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
