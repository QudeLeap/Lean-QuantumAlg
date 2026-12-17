/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.QuantumTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Initialization
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.MemberLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.RetryLaw
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.OddTime
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Support
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OddTime.Batch

/-! # Genuine chronological support across the opening and repeated paid RSA batches -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (specification : Input N) (environment : Model.Environment) {Reference : Register}

private lemma next_batch_ready (count : Nat) (index : Fin count)
    {History : Type} [Fintype History]
    (incoming : State (Bank base noQuantum N count) Reference (Model.HiddenState × History))
    (ready : BeforeBatch base noQuantum N modulus count incoming) :
    BeforeBatch base noQuantum N modulus count
      ((nextBatch base noQuantum N modulus specification count index).execute
        environment Reference incoming) := by
  let code := nextBatch base noQuantum N modulus specification count index
  let seed := memberSeed base noQuantum N count
  let property := live base noQuantum N modulus count
  have seeded : BasisSeeded.Holds seed incoming := ready.1
  have admitted : ∀ entry, 0 < (incoming.block entry).mass → property entry.1 := ready.2
  have actual : ReadyAfterPrefix environment incoming seed property code :=
    (nextBatch_contract base noQuantum N modulus specification count environment
      (Reference := Reference) (History := History) index incoming seeded admitted).1
  exact RunReady.ofPrefix environment incoming seed property code actual

private lemma later_batches_time (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    {History : Type} [Fintype History]
    (incoming : State (Bank base noQuantum N (later + 1)) Reference (Model.HiddenState × History))
    (ready : BeforeBatch base noQuantum N modulus (later + 1) incoming) :
    let body := fun index : Fin later =>
      nextBatch base noQuantum N modulus specification (later + 1) index.succ
    SupportedTime (Circuit.forRange later body) environment incoming
      (later * membersOddQuantumTimeBound N) := by
  let count := later + 1
  let body := fun index : Fin later =>
    nextBatch base noQuantum N modulus specification count index.succ
  let invariant {H : Type} [Fintype H] :=
    BeforeBatch base noQuantum N modulus count (Reference := Reference) (History := H)
  have preserve (index : Fin later) {H : Type} [Fintype H]
      (state : State (Bank base noQuantum N count) Reference (Model.HiddenState × H))
      (current : invariant state) : invariant ((body index).execute environment Reference state) :=
    next_batch_ready base noQuantum N modulus specification environment count index.succ
      state current
  have step (index : Fin later) {H : Type} [Fintype H]
      (state : State (Bank base noQuantum N count) Reference (Model.HiddenState × H))
      (valid : invariant state) :
      SupportedTime (body index) environment state (membersOddQuantumTimeBound N) :=
    later_batch_time base noQuantum N modulus specification environment largeWidth odd count
      index.succ state valid
  exact SupportedTime.forRange environment (@invariant) later body _ (@preserve) (@step)
    incoming ready

private lemma opening_time (later : Nat)
    (path : (firstMemberPrefix base noQuantum N modulus later).Path) :
    (firstMemberPrefix base noQuantum N modulus later).quantumTime path ≤ 1 := by
  let count := later + 1
  have source : (firstSource base N modulus later).quantumTime path.2.1 = 0 :=
    Source.draw_quantumTime_zero N _ _ _ path.2.1
  have initialized := prepareBank_quantumTime_le base noQuantum N modulus count path.2.2.1
  have setup := setupBatch_quantumTime_zero base noQuantum N modulus count 0 path.2.2.2
  have reserve := allocation_depth base N count Resource.Event.quantumDuration path.1
  change (allocate base N count).depth Resource.Event.quantumDuration path.1 +
    ((firstSource base N modulus later).quantumTime path.2.1 +
      ((prepareBank base noQuantum N modulus count).quantumTime path.2.2.1 +
        (setupBatch base noQuantum N modulus count 0).quantumTime path.2.2.2)) ≤ 1
  rw [reserve, source, setup, Nat.add_zero, Nat.zero_add, Nat.zero_add]
  exact initialized

omit configuration in
private lemma positive_time_formula (later size : Nat) :
    1 + (size + (later * size + 0)) = 1 + (later + 1) * size := by
  rw [Nat.add_zero, Nat.succ_mul later, Nat.add_comm (later * size) size]

private lemma positive_first_ready (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N) (later : Nat)
    {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    let count := later + 1
    let opening := firstMemberPrefix base noQuantum N modulus later
    let first := membersAndRecover base noQuantum N modulus specification count 0
    let prepared := opening.execute environment Reference state
    SupportedTime first environment prepared (membersOddQuantumTimeBound N) ∧
      BeforeBatch base noQuantum N modulus count
        (first.execute environment Reference prepared) := by
  let count := later + 1
  let opening := firstMemberPrefix base noQuantum N modulus later
  let prepared := opening.execute environment Reference state
  have ready := firstMemberPrefix_ready base noQuantum N modulus specification later
    environment state admitted
  let first := membersAndRecover base noQuantum N modulus specification count 0
  let seed := memberSeed base noQuantum N count
  let property := live base noQuantum N modulus count
  have initial := measured_recovered_time base noQuantum N modulus specification environment
    largeWidth odd count 0 prepared ready.1 (fun entry active => (ready.2 entry active).1)
  have actual : ReadyAfterPrefix environment prepared seed property first :=
    (members_recover_contract base noQuantum N modulus specification count
      0 environment prepared ready.1 ready.2).1
  exact ⟨initial, RunReady.ofPrefix environment prepared seed property first actual⟩

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
