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

/-! # The genuine measured member and actual later batch have the original quantum clock -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

noncomputable section

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

/-- Same independent odd arithmetic and measured feedback for every member in a batch. -/
def membersOddQuantumTimeBound (N : Nat) : Nat :=
  membersPerBatch * Member.Trial.roundOddQuantumTimeBound
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (specification : Input N) (environment : Model.Environment) {Reference : Register}

private abbrev Bank (count : Nat) := bankContext base noQuantum N count

omit configuration in
private lemma source_odd (specification : Input N) (odd : Odd N) :
    Member.OddModulus (arithmeticBits N) (modulusWord N).toNat := by
  refine ⟨?_, (modulusWord N).isLt, ?_⟩
  · rw [measuredRSA_modulusWord_toNat]
    exact Nat.zero_lt_of_lt specification.modulus_gt_one
  · change (BitVec.ofNat (arithmeticBits N) (modulusWord N).toNat).toNat.testBit 0 = true
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (modulusWord N).isLt]
    exact measuredRSA_modulusWord_lowBit odd

include specification in
private lemma members_supported_time (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N)
    (count : Nat) (batch : Fin count) {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (ready : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1)) :
    SupportedTime (members base noQuantum N modulus count batch) environment state
      (membersOddQuantumTimeBound N) := by
  let cells := frameCells base N count
  exact Member.Trial.physical_rounds_odd_quantumTime
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) largeWidth
    (ClassicalRoutines.FirstAccepted.cellRead cells.generator)
    (ClassicalRoutines.FirstAccepted.cellRead cells.target)
    (frameModulus N count modulus) environment (modulusWord N) (sourceEncoding specification)
    (source_odd N specification odd) (generatorAt base N count batch) (targetAt base N count batch)
    membersPerBatch (packedDestination base N count batch)
    (members_input_after_write base N count batch modulus) state seeded ready

private lemma measured_recovered_time (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N)
    (count : Nat) (batch : Fin count) {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      batchInputDomain base N count modulus batch (callerView base noQuantum N count entry.1)) :
    SupportedTime (membersAndRecover base noQuantum N modulus specification count batch)
      environment state (membersOddQuantumTimeBound N) := by
  let sample := members base noQuantum N modulus count batch
  let recoverCode := recover base noQuantum N modulus specification count batch
  let sampled := sample.execute environment Reference state
  have first := members_supported_time base noQuantum N modulus specification environment
    largeWidth odd count batch state seeded admitted
  have last : SupportedTime recoverCode environment sampled 0 :=
    SupportedTime.ofBound environment recoverCode sampled
      (fun path => (recover_quantumTime_zero base noQuantum N modulus specification count
        batch path).le)
  exact SupportedTime.rebound environment _ state
    (SupportedTime.seq environment sample recoverCode state first last) (Nat.add_zero _)

private abbrev BeforeBatch (count : Nat) {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N count) Reference (Model.HiddenState × History)) : Prop :=
  RunReady (memberSeed base noQuantum N count)
    (fun entry => (entry.read (liveModulus base noQuantum N count modulus)).toNat = N) state

private lemma later_batch_time (largeWidth : 5 ≤ arithmeticBits N) (odd : Odd N)
    (count : Nat) (batch : Fin count) {History : Type} [Fintype History]
    (state : State (Bank base noQuantum N count) Reference (Model.HiddenState × History))
    (ready : BeforeBatch base noQuantum N modulus count state) :
    SupportedTime (nextBatch base noQuantum N modulus specification count batch)
      environment state (membersOddQuantumTimeBound N) := by
  let draw := nextSource base noQuantum N modulus count batch
  let setup := setupBatch base noQuantum N modulus count batch
  let measure := membersAndRecover base noQuantum N modulus specification count batch
  let drawn := draw.execute environment Reference state
  let prepared := setup.execute environment Reference drawn
  have seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state := ready.1
  have drawSeed := Source.draw_seeded N (liveModulus base noQuantum N count modulus)
      (bankWrite noQuantum N count (parameterRef base N count batch))
      (bankWrite noQuantum N count (sampleRef base N count batch)) environment
      (memberSeed base noQuantum N count) state seeded
  have drawAdmitted := next_draw_admission base noQuantum N modulus specification count
    environment batch state ready.2
  have setupSeed := setupBatch_seeded base noQuantum N modulus count batch environment
    drawn drawSeed
  have setupAdmitted := setupBatch_supported base noQuantum N count modulus batch specification
    environment Reference drawn (fun entry active => by
      have matched := drawAdmitted entry active
      refine ⟨matched.1, ⟨Source.chosenSample N (storedSample base N count batch)
        (callerView base noQuantum N count entry.1), ?_⟩⟩
      exact (bank_parameter_read base noQuantum N count batch entry.1).symm.trans matched.2)
  have measureTime := measured_recovered_time base noQuantum N modulus specification environment
    largeWidth odd count batch prepared setupSeed setupAdmitted
  have drawTime : SupportedTime draw environment state 0 :=
    SupportedTime.ofBound environment draw state
      (fun path => (Source.draw_quantumTime_zero N _ _ _ path).le)
  have setupTime : SupportedTime setup environment drawn 0 :=
    SupportedTime.ofBound environment setup drawn
      (fun path => (setupBatch_quantumTime_zero base noQuantum N modulus count batch path).le)
  have allTime := SupportedTime.seq environment draw (setup.seq measure) state drawTime
    (SupportedTime.seq environment setup measure drawn setupTime measureTime)
  exact SupportedTime.rebound environment _ state allTime
    (by simp only [Nat.zero_add])

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
