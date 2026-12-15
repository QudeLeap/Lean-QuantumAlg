/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Call
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Children
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Query
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Quantum.Square
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Scoped.Chain.NativeResources

/-! # One scalar sum for gate counts and serial time of the actual point chain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit
open Arithmetic.Point.Chain.Program (ChildBounds)
open Arithmetic.Point.Call.Control.PreciseResources (enableCount transferTime)
open Query.Sparse.Source Query.Sparse.Source.WindowProgramData

noncomputable section

private def total (seed : Nat) (queries : Fin 6 → Nat)
    (enable division multiplication square normal reflect : Nat) :=
  seed + ((List.finRange 6).map queries).sum + 6 * enable + division + multiplication +
    square + 2 * normal + reflect

private lemma sum_le (a : ChildBounds) (seed : Nat) (queries : Fin 6 → Nat)
    (enable division multiplication square normal reflect : Nat)
    (hs : a.seed + a.unseed ≤ seed) (hq : ∀ i, a.query i = queries i)
    (he : a.enable = enable) (hc : a.clearEnable = enable)
    (hd : a.division ≤ division) (hm : a.multiplication ≤ multiplication)
    (hx : a.subtractSquare = square) (hn : a.normal = normal) (hb : a.clearNormal = normal)
    (hr : a.reflect = reflect) :
    chainLimit a ≤ total seed queries enable division multiplication square normal reflect := by
  have querySum : ((List.finRange 6).map queries).sum =
      queries 0 + (queries 1 + (queries 2 + (queries 3 + (queries 4 + (queries 5 + 0))))) :=
    rfl
  unfold total chainLimit
  rw [querySum, hq, hq, hq, hq, hq, hq]
  omega

def Rates.gateLimit (r : Rates) (w high low : Nat) (c : AlgorithmGate.Coordinate) : Nat :=
  let width := high + low
  total (singleGateLimit (8 + (width + 1)) c)
    (fun i => scopedQueryGateLimit w r.kernel.add high low i c)
    (enableCount c width) (r.gates .division c width) (r.gates .multiplication c width)
    (r.kernel.squareGates w c) (normalGateLimit w c) (r.reflection c)

def Rates.timeLimit (r : Rates) (w high low : Nat) : Nat :=
  let width := high + low
  total 3 (scopedQueryTimeLimit w r.kernel.add high low) (transferTime .normal width)
    (r.time .division width) (r.time .multiplication width)
    (r.kernel.squareTime w) (normalTimeLimit w) r.reflectionTime

private lemma seed_total (width : Nat) (c : AlgorithmGate.Coordinate) :
    singleGateLimit 4 c + singleGateLimit (width + 1) c + singleGateLimit 4 c =
      singleGateLimit (8 + (width + 1)) c := by
  cases c <;> simp [singleGateLimit]; omega

private lemma adjust {a width target : Nat} {f : Nat → Nat}
    (eq : width = target) (h : a ≤ f width) : a ≤ f target :=
  h.trans_eq (congrArg f eq)

variable {p : Arithmetic.Sparse.Parameters} {w high low : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : high + low ≤ 15}
  {r : Rates} (ok : Certified p w r) (data : WindowProgramData p w high low ctx bounded)
  (width : data.physical.width = high + low)

attribute [local irreducible] UnitaryCircuit.eventCost UnitaryCircuit.evaluatedEventDepth
  ResourcePool.count scopedQueryGateLimit scopedQueryTimeLimit

include ok width in
lemma gate_limit (services : ClassicalOracleModel) (c : AlgorithmGate.Coordinate) :
    data.physicalScopedChainGateLimit services
      (Reflection.Sparse.fastProgram p data.physical.within) c ≤
        r.gateLimit w high low c := by
  let slot := data.physical
  have positive : 1 ≤ w := Nat.le_trans (by decide : 1 ≤ 2)
    ((Arithmetic.Sparse.atLeastTwo p).trans slot.within)
  have seed := Nat.add_le_add (seed_native_gate_le slot c)
    (digit_hadamard_gate slot slot.stream (high + low) bounded c).le
  have initial := (Nat.add_le_add seed (unseed_gate_le data c)).trans_eq
    (seed_total _ c)
  have query := fun i => scopedQuery_gateEnvelope_eq r.kernel.add ok.kernel.add data.source
    slot.within services i c
  have selected := (enable_gate w slot.stream slot.width slot.widthBound c).trans
    (congrArg (enableCount c) width)
  have clear := (clear_enable_gate w slot.stream slot.width slot.widthBound c).trans
    (congrArg (enableCount c) width)
  have square := (common_square_count ok.kernel slot c).trans
    (congrArg (fun n => r.kernel.squareGates n c) ok.width)
  exact sum_le (gateBounds data services (Reflection.Sparse.fastProgram p slot.within) c)
    _ (fun i => scopedQueryGateLimit w r.kernel.add high low i c) _ _ _ _ _ _
    initial query selected clear (adjust width (ok.gates slot .division c))
    (adjust width (ok.gates slot .multiplication c)) square (normal_gate positive c)
    (clear_normal_gate positive c) (ok.reflect slot.within c)

include ok width in
lemma time_limit :
    data.physicalScopedChainTimeLimit (Reflection.Sparse.fastProgram p data.physical.within) ≤
        r.timeLimit w high low := by
  let slot := data.physical
  have seed := Nat.add_le_add (seed_native_time_le slot)
    (digit_hadamard_time slot slot.stream (high + low) bounded).le
  have initial := Nat.add_le_add seed (unseed_time_le data)
  have query := fun i => scopedQuery_timeEnvelope_eq r.kernel.add ok.kernel.add data.source
    slot.within i
  have selected := (enable_time w slot.stream slot.width slot.widthBound).trans
    (congrArg (transferTime .normal) width)
  have clear := (clear_enable_time w slot.stream slot.width slot.widthBound).trans
    (congrArg (transferTime .normal) width)
  have square := (common_square_time ok.kernel slot).trans (congrArg r.kernel.squareTime ok.width)
  exact sum_le (timeBounds data (Reflection.Sparse.fastProgram p slot.within))
    3 (scopedQueryTimeLimit w r.kernel.add high low) _ _ _ _ _ _
    initial query selected clear (adjust width (ok.time slot .division))
    (adjust width (ok.time slot .multiplication)) square (normal_time w)
    (clear_normal_time w) (ok.reflectTime slot.within)

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
