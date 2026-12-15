/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch.Law
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.EventCount
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Pool.Opening
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Pool
import all QuantumAlg.Core.Execution.Circuit.Support.Pool
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.QuantumTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Chain
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Path

/-! # All-path event and quantum-time bounds for the stored-modulus RSA program -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical

noncomputable section

private def GateLimit {pre post : RuntimeCtx .quantum} (gate : AlgorithmGate.Coordinate)
    (code : Circuit Model pre post true) (limit : Nat) : Prop :=
  ∀ path, ResourcePool.count (.gate gate : Resource.Event Model)
    (Circuit.projectedPool Circuit.keepQuantumEvent code path) ≤ limit

private lemma GateLimit.seq {pre middle post : RuntimeCtx .quantum}
    {gate : AlgorithmGate.Coordinate} {first : Circuit Model pre middle true}
    {last : Circuit Model middle post true} {a b : Nat}
    (left : GateLimit gate first a) (right : GateLimit gate last b) :
    GateLimit gate (first.seq last) (a + b) := by
  intro path
  rw [Circuit.projectedPool_seq, ResourcePool.count_add]
  exact Nat.add_le_add (left path.1) (right path.2)

private lemma GateLimit.zero {pre post : RuntimeCtx .quantum} (gate : AlgorithmGate.Coordinate)
    (code : Circuit Model pre post true)
    (empty : ∀ path, Circuit.projectedPool Circuit.keepQuantumEvent code path = 0) :
    GateLimit gate code 0 := by
  intro path
  rw [empty path]
  exact Nat.le_refl 0

private lemma GateLimit.forRange {ctx : RuntimeCtx .quantum} {gate : AlgorithmGate.Coordinate}
    (count : Nat) (body : Fin count → Circuit Model ctx ctx true) (bound : Nat)
    (step : ∀ i, GateLimit gate (body i) bound) :
    GateLimit gate (Circuit.forRange count body) (count * bound) := by
  induction count with
  | zero =>
      intro path
      rw [Nat.zero_mul]
      exact Nat.le_refl 0
  | succ count ih =>
      have rest := ih (fun i => body i.succ) (fun i => step i.succ)
      intro path
      exact ((step 0).seq rest path).trans_eq
        ((Nat.add_comm bound (count * bound)).trans (Nat.succ_mul count bound).symm)

/-- Every quantum event keeps its multiplicity when classical work is filtered out. -/
lemma quantumProjection_count {pre post : RuntimeCtx .quantum}
    (code : Circuit Model pre post true) (path : code.Path)
    (event : Resource.Event Model) (kept : Circuit.keepQuantumEvent event = true) :
    ResourcePool.count event (Circuit.projectedPool Circuit.keepQuantumEvent code path) =
      ResourcePool.count event (code.resourcePool path) := by
  change Multiset.count event
    ((code.resourcePool path).filter (fun key => Circuit.keepQuantumEvent key = true)) = _
  exact Multiset.count_filter_of_pos kept

/-- Projecting to quantum events preserves every native gate count on the same path. -/
lemma gateCount_projected {pre post : RuntimeCtx .quantum}
    (gate : AlgorithmGate.Coordinate) (code : Circuit Model pre post true) (path : code.Path) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      (Circuit.projectedPool Circuit.keepQuantumEvent code path) =
      ResourcePool.count (.gate gate : Resource.Event Model) (code.resourcePool path) :=
  quantumProjection_count code path (.gate gate) rfl

/-- Each real batch includes all its sampling members. The initial preparation is the only
other part that can emit a gate. Its budget contains one possible native single-qubit gate. -/
def positiveAllPathGateBound [Configuration] (N count : Nat) (gate : AlgorithmGate.Coordinate) :=
  ResourcePool.count (.gate gate : Resource.Event Model)
    (preparationQuantumBudget (arithmeticBits N))
    + count * (membersPerBatch * roundEventCountBound N)

private lemma positiveGate_sum (opening row later : Nat) :
    opening + (row + (later * row + 0)) = opening + (later + 1) * row := by
  rw [Nat.succ_mul]
  omega

/-- A per-batch gate allowance composes with the actual preparation and all later batches. -/
lemma positive_gateCount_le_of_members [Configuration] (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (later : Nat) (gate : AlgorithmGate.Coordinate)
    (rowBudget : Nat)
    (sample : ∀ (batch : Fin (later + 1))
      (path : (members base quiet N modulus (later + 1) batch).Path),
      ResourcePool.count (.gate gate : Resource.Event Model)
        ((members base quiet N modulus (later + 1) batch).resourcePool path) ≤ rowBudget)
    (path : (positiveCode base quiet N modulus specification later).Path) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      ((positiveCode base quiet N modulus specification later).resourcePool path) ≤
      ResourcePool.count (.gate gate : Resource.Event Model)
        (preparationQuantumBudget (arithmeticBits N)) + (later + 1) * rowBudget := by
  let count := later + 1
  have sampled (batch : Fin count) : GateLimit gate (members base quiet N modulus count batch)
      rowBudget := by
    intro selected
    rw [gateCount_projected]
    exact sample batch selected
  have recovered (batch : Fin count) : GateLimit gate
      (membersAndRecover base quiet N modulus specification count batch) rowBudget := by
    have empty := GateLimit.zero gate (recover base quiet N modulus specification count batch)
      (recover_quantumPool_zero base quiet N modulus specification count batch)
    intro selected
    exact ((sampled batch).seq empty selected).trans_eq (Nat.add_zero _)
  have next (batch : Fin count) : GateLimit gate
      (nextBatch base quiet N modulus specification count batch) rowBudget := by
    let draw := nextSource base quiet N modulus count batch
    have first := GateLimit.zero gate draw
      (fun selected => Source.draw_quantumPool_zero N _ _ _ selected)
    have setup := GateLimit.zero gate (setupBatch base quiet N modulus count batch)
      (setupBatch_quantumPool_zero base quiet N modulus count batch)
    intro selected
    exact (first.seq (setup.seq (recovered batch)) selected).trans_eq (by omega)
  have rest := GateLimit.forRange later
    (fun i => nextBatch base quiet N modulus specification count i.succ) rowBudget
    (fun i => next i.succ)
  have selection := GateLimit.zero gate (select base quiet N count)
    (select_quantumPool_zero base quiet N count)
  have start : GateLimit gate (firstMemberPrefix base quiet N modulus later)
      (ResourcePool.count (.gate gate : Resource.Event Model)
        (preparationQuantumBudget (arithmeticBits N))) := fun selected =>
    ResourcePool.le_iff_count.mp (opening_quantumPool base quiet N modulus later selected) _
  have actual := start.seq ((recovered 0).seq (rest.seq selection)) path
  rw [← gateCount_projected]
  exact actual.trans_eq (positiveGate_sum _ rowBudget later)

lemma positive_allPath_gateCount_le [Configuration] (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (later : Nat) (gate : AlgorithmGate.Coordinate)
    (path : (positiveCode base quiet N modulus specification later).Path) :
    ResourcePool.count (.gate gate : Resource.Event Model)
      ((positiveCode base quiet N modulus specification later).resourcePool path) ≤
      positiveAllPathGateBound N (later + 1) gate := by
  exact positive_gateCount_le_of_members base quiet N modulus specification later gate
    (membersPerBatch * roundEventCountBound N) (fun batch selected =>
      (Multiset.count_le_card _ _).trans
        (members_count base quiet N modulus (later + 1) batch selected)) path


private lemma samplingTime_add {a b c d e m k : Nat} (ha : a ≤ 1) (hb : b ≤ m)
    (hc : c = 0) (hd : d ≤ k * m) (he : e = 0) :
    a + ((b + c) + (d + e)) ≤ 1 + (k + 1) * m := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Only initial quantum-bank preparation and the actual sampling members contribute quantum
duration. Every syntactic path obeys the independent all-modulus member bound. -/
lemma positive_allPath_samplingTime_le [Configuration] (base : RuntimeCtx .quantum)
    (quiet : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (later : Nat)
    (path : (positiveCode base quiet N modulus specification later).Path) :
    (positiveCode base quiet N modulus specification later).quantumTime path ≤
      1 + (later + 1) * membersQuantumTimeBound N := by
  let count := later + 1
  let body := fun index : Fin later => nextBatch base quiet N modulus specification count index.succ
  have each (index : Fin later) (selected : (body index).Path) :
      (body index).depth Resource.Event.quantumDuration selected ≤ membersQuantumTimeBound N :=
    (nextBatch_quantumTime_eq_members base quiet N modulus specification count index.succ selected)
      |>.trans_le (members_quantumTime_le_bound base quiet N modulus count
        index.succ selected.2.2.1)
  have batches : (Circuit.forRange later body).quantumTime path.2.2.1 ≤
      later * membersQuantumTimeBound N := by
    change (Circuit.forRange later body).depth Resource.Event.quantumDuration path.2.2.1 ≤ _
    calc
      _ = ∑ index, (body index).depth Resource.Event.quantumDuration
          (Circuit.forRangeComponentPath later body path.2.2.1 index) :=
        Circuit.forRange_depth_eq_sum later body Resource.Event.quantumDuration path.2.2.1
      _ ≤ ∑ _index : Fin later, membersQuantumTimeBound N :=
        Finset.sum_le_sum (fun index _ => each index _)
      _ = _ := by simp
  have opening := opening_time base quiet N modulus later path.1
  have initial := members_quantumTime_le_bound base quiet N modulus count 0 path.2.1.1
  have recovery := recover_quantumTime_zero base quiet N modulus specification count 0 path.2.1.2
  have finalSelect := select_quantumTime_zero base quiet N count path.2.2.2
  change (firstMemberPrefix base quiet N modulus later).quantumTime path.1 +
    (((members base quiet N modulus count 0).quantumTime path.2.1.1 +
      (recover base quiet N modulus specification count 0).quantumTime path.2.1.2) +
      ((Circuit.forRange later body).quantumTime path.2.2.1 +
        (select base quiet N count).quantumTime path.2.2.2)) ≤ _
  exact samplingTime_add opening initial recovery batches finalSelect

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
