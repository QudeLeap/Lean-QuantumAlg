/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation

/-! # Shared accounting of serial native retry constituents -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost

open Execution EncodedBit

noncomputable section

abbrev nativeGateCount {services : ClassicalOracleModel} {pre post : RuntimeCtx .quantum}
    {allows : Bool} (focus : AlgorithmGate.Coordinate)
    (code : Circuit (StoredWordInput.model services) pre post allows) (path : code.Path) : Nat :=
  ResourcePool.count (Resource.Event.gate (model := StoredWordInput.model services) focus)
    (code.resourcePool path)

def NativeGateBound {services : ClassicalOracleModel} {pre post : RuntimeCtx .quantum}
    (focus : AlgorithmGate.Coordinate)
    (code : Circuit (StoredWordInput.model services) pre post) (limit : Nat) : Prop :=
  ∀ path : code.Path, nativeGateCount focus code path ≤ limit

def NativeTimeBound {services : ClassicalOracleModel} {pre post : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) pre post) (limit : Nat) : Prop :=
  ∀ path : code.Path, code.quantumTime path ≤ limit

lemma gate_bound_seq {services : ClassicalOracleModel}
    {pre mid post : RuntimeCtx .quantum} (focus : AlgorithmGate.Coordinate)
    (first : Circuit (StoredWordInput.model services) pre mid)
    (second : Circuit (StoredWordInput.model services) mid post)
    {left right : Nat} (firstBound : NativeGateBound focus first left)
    (secondBound : NativeGateBound focus second right) :
    NativeGateBound focus (first.seq second) (left + right) :=
  fun path => (Circuit.resourcePool_count_seq first second
    (Resource.Event.gate (model := StoredWordInput.model services) focus) path).le.trans
      (Nat.add_le_add (firstBound path.1) (secondBound path.2))

lemma time_bound_seq {services : ClassicalOracleModel}
    {pre mid post : RuntimeCtx .quantum}
    (first : Circuit (StoredWordInput.model services) pre mid)
    (second : Circuit (StoredWordInput.model services) mid post)
    {left right : Nat} (firstBound : NativeTimeBound first left)
    (secondBound : NativeTimeBound second right) :
    NativeTimeBound (first.seq second) (left + right) :=
  fun path => (Circuit.quantumTime_seq first second path.1 path.2).le.trans
    (Nat.add_le_add (firstBound path.1) (secondBound path.2))

lemma gate_bound_of_limit_eq {services : ClassicalOracleModel}
    {pre post : RuntimeCtx .quantum} {focus : AlgorithmGate.Coordinate}
    {code : Circuit (StoredWordInput.model services) pre post}
    {left right : Nat} (same : left = right) (bounded : NativeGateBound focus code left) :
    NativeGateBound focus code right := by
  subst right
  exact bounded

lemma time_bound_of_limit_eq {services : ClassicalOracleModel}
    {pre post : RuntimeCtx .quantum} {code : Circuit (StoredWordInput.model services) pre post}
    {left right : Nat} (same : left = right) (bounded : NativeTimeBound code left) :
    NativeTimeBound code right := by
  subst right
  exact bounded

def NoNonclassicalEvents {model : ExecutionModel}
    {pre post : RuntimeCtx model.kind} (code : Circuit model pre post) : Prop :=
  ∀ event : Resource.Event model, (∀ coordinate, event ≠ .classicalOperation coordinate) →
    ∀ path : code.Path, ResourcePool.count event (code.resourcePool path) = 0

lemma nonclassical_zero_time {model : ExecutionModel} {pre post : RuntimeCtx model.kind}
    (code : Circuit model pre post) (zero : NoNonclassicalEvents code)
    (path : code.Path) : code.quantumTime path = 0 := by
  have work : ResourcePool.weightedCount Resource.Event.quantumDuration
      (code.resourcePool path) = 0 := by
    apply ResourcePool.weightedCount_eq_zero_of_mem
    intro event present
    cases event with
    | classicalOperation coordinate => rfl
    | classicalQuery coordinate => rfl
    | preparation dimension => rfl
    | measurement dimension => rfl
    | gate coordinate =>
      have missing := zero (.gate coordinate) (fun _ same => nomatch same) path
      exact False.elim ((Multiset.count_eq_zero.mp missing) present)
    | oracle coordinate =>
      have missing := zero (.oracle coordinate) (fun _ same => nomatch same) path
      exact False.elim ((Multiset.count_eq_zero.mp missing) present)
  exact Nat.eq_zero_of_le_zero
    ((code.depth_le_weightedCount_of_pool_le Resource.Event.quantumDuration
      (code.resourcePool path) path le_rfl).trans_eq work)

lemma nonclassical_zero_gate {services : ClassicalOracleModel}
    {pre post : RuntimeCtx .quantum}
    (code : Circuit (StoredWordInput.model services) pre post) (zero : NoNonclassicalEvents code)
    (focus : AlgorithmGate.Coordinate) : NativeGateBound focus code 0 :=
  fun path => (zero (Resource.Event.gate (model := StoredWordInput.model services) focus)
    (fun _ same => nomatch same) path).le

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Cost
