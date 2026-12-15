/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Support.Pool
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Events
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Ledger
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.OddTime
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Sequence

/-! # Actual supported quantum events of the real sampled, packed and reloaded round -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

open Execution ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured

attribute [local instance] Classical.decEq

noncomputable section

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

/-- Keep quantum events, including preparation and measurement at their native dimensions. -/
abbrev keepQuantum : Resource.Event model → Bool :=
  Circuit.keepQuantumEvent

/-- Remove the actual classical instructions from a separately specified event allowance. -/
def quantumPart (pool : ResourcePool model) : ResourcePool model :=
  pool.filter (fun event => keepQuantum event = true)

/-- Both feedback streams, the measured bank reset and a possible paid X are charged. -/
def roundOddQuantumPool (m ell width : Nat) : ResourcePool model :=
  Member.programOddQuantumPool m ell width +
    (quantumPart (BankReset.eventBudget width) + quantumPart (Preparation.seedEventBudget width))

private lemma sampled_supported_pool (environment : model.Environment) (large : 5 ≤ width + 1)
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      Member.OddModulus (width + 1) (entry.1.read
        (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat)
    (returned : Store (MemberBank caller noQuantum m ell width) × (model.HiddenState × (History ×
      (sampled caller noQuantum m ell (width + 1) generator target modulus result).Path)))
    (positive : 0 < (((sampled caller noQuantum m ell (width + 1) generator target modulus
      result).execute environment Reference incoming).block returned).mass) :
    Circuit.projectedPool keepQuantum
      (sampled caller noQuantum m ell (width + 1) generator target modulus result)
      returned.2.2.2 ≤ Member.programOddQuantumPool m ell (width + 1) := by
  let member := Member.program caller noQuantum m ell (width + 1) generator target modulus
  let packed := pack caller noQuantum m ell (width + 1) result
  obtain ⟨⟨observed, approved, same⟩, _⟩ :=
    Circuit.seq_path_support environment member packed incoming returned positive
  have bound := Member.supported_block_odd_quantumPool caller noQuantum m ell width
    generator target modulus environment large Reference incoming admitted observed approved
  change ResourcePool.ofList
    (((sampled caller noQuantum m ell (width + 1) generator target modulus result).eventTrace
      returned.2.2.2).filter keepQuantum) ≤ _
  let selected : (member.seq packed).Path := returned.2.2.2
  have prior : Circuit.projectedPool keepQuantum member selected.1 ≤
      Member.programOddQuantumPool m ell (width + 1) :=
    same ▸ bound
  rw [sampled_trace, List.filter_append]
  change ResourcePool.ofList ((member.eventTrace selected.1).filter keepQuantum ++ []) ≤ _
  rw [List.append_nil]
  exact prior

/-- The real retained round has both original quantum ledgers and all physical restart events. -/
lemma round_supported_pool (environment : model.Environment) (large : 5 ≤ width + 1)
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      Member.OddModulus (width + 1) (entry.1.read
        (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat)
    (returned : Store (MemberBank caller noQuantum m ell width) × (model.HiddenState × (History ×
      (round caller noQuantum m ell (width + 1) generator target modulus result).Path)))
    (positive : 0 < (((round caller noQuantum m ell (width + 1) generator target modulus
      result).execute environment Reference incoming).block returned).mass) :
    Circuit.projectedPool keepQuantum
      (round caller noQuantum m ell (width + 1) generator target modulus result)
      returned.2.2.2 ≤ roundOddQuantumPool m ell (width + 1) := by
  let active := sampled caller noQuantum m ell (width + 1) generator target modulus result
  let reset := BankReset.code caller noQuantum m ell (width + 1)
  let wires := context_wires caller noQuantum m ell (width + 1)
  let input := Stream.input caller noQuantum m ell (width + 1) modulus
  let seed := Preparation.seedProgram (width + 1) wires input
  obtain ⟨⟨observed, approved, same⟩, _⟩ :=
    Circuit.seq_path_support environment active (reset.seq seed) incoming returned positive
  have first := sampled_supported_pool caller noQuantum m ell width generator target modulus
    result environment large incoming admitted observed approved
  let selected : (active.seq (reset.seq seed)).Path := returned.2.2.2
  have left : Circuit.projectedPool keepQuantum active selected.1 ≤
      Member.programOddQuantumPool m ell (width + 1) :=
    same ▸ first
  have middle := Circuit.projectedPool_le_filter keepQuantum reset selected.2.1 _
    (BankReset.measuredBankReset_events caller noQuantum m ell (width + 1) selected.2.1)
  have last := Circuit.projectedPool_le_filter keepQuantum seed selected.2.2 _
    (Preparation.seedProgram_pool_le (width + 1) wires input selected.2.2)
  have step := Circuit.projectedPool_seq keepQuantum reset seed selected.2
  exact (Circuit.projectedPool_seq keepQuantum active (reset.seq seed) selected).trans_le
    (add_le_add left (step.trans_le (add_le_add middle last)))

section Range

variable {sourceWidth : Nat} (sourceWord : BitVec sourceWidth)
  (encoding : UnitEncoding sourceWord.toNat (workspaceBits sourceWidth))
  (generatorAt targetAt : Store caller → (ZMod sourceWord.toNat)ˣ)

include encoding in
/-- Every actual measured member of the native batch retains the full quantum ledger. -/
lemma range_supported_odd_pool (environment : model.Environment) (large : 5 ≤ width + 1)
    (oddModulus : Member.OddModulus (width + 1) sourceWord.toNat)
    (count : Nat) (results : Fin count → CWriteRef caller (.bits (resultBits m ell)))
    (writable : ∀ index (store : Store caller),
      inputAllowed caller width generator target modulus sourceWord generatorAt targetAt store →
      ∀ outcome : Outcome (registerParameters m ell sourceWidth),
      inputAllowed caller width generator target modulus sourceWord generatorAt targetAt
        (store.write (results index) (.bits outcome)))
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (ready : readyForRound caller noQuantum m ell width generator target modulus sourceWord
      generatorAt targetAt incoming) :
    let body := fun index =>
      round caller noQuantum m ell (width + 1) generator target modulus (results index)
    let code := Circuit.forRange count body
    ∀ output, 0 < ((code.execute environment Reference incoming).block output).mass →
      Circuit.projectedPool keepQuantum code output.2.2.2 ≤
        count • roundOddQuantumPool m ell (width + 1) := by
  let : NeZero sourceWord.toNat := ⟨Nat.ne_of_gt oddModulus.1⟩
  let body := fun index =>
    round caller noQuantum m ell (width + 1) generator target modulus (results index)
  let invariant {H : Type} [Fintype H] :=
    readyForRound caller noQuantum m ell width generator target modulus sourceWord
      generatorAt targetAt (Reference := Reference) (History := H)
  have preserve (index : Fin count) {H : Type} [Fintype H]
      (state : State (MemberBank caller noQuantum m ell width) Reference
        (model.HiddenState × H)) (current : invariant state) :
      invariant ((body index).execute environment Reference state) :=
    actual_round_ready caller noQuantum m ell width generator target modulus environment
      sourceWord encoding generatorAt targetAt oddModulus.1 (Nat.le_of_lt oddModulus.2.1)
      (results index) state current.1 current.2 (writable index)
  have bounded (index : Fin count) {H : Type} [Fintype H]
      (state : State (MemberBank caller noQuantum m ell width) Reference
        (model.HiddenState × H)) (current : invariant state) :
      ∀ returned, 0 < ((Circuit.execute (body index) environment Reference state).block
        returned).mass →
        Circuit.projectedPool keepQuantum (body index) returned.2.2.2 ≤
          roundOddQuantumPool m ell (width + 1) := by
    intro returned positive
    apply round_supported_pool caller noQuantum m ell width generator target modulus
      (results index) environment large state ?_ returned positive
    intro entry active
    have parentValue := (current.2 entry active).1
    have transport := round_parent_read caller noQuantum m ell width modulus entry.1
    have modulusValue := (congrArg CShape.Value.toNat transport).trans parentValue
    exact modulusValue.symm ▸ oddModulus
  exact Circuit.forRange_supported_projectedPool_le environment keepQuantum
    (@invariant) count body _ (@preserve) (@bounded) incoming ready

end Range

/-- The actual physical-width sequence obeys its independent quantum pool. -/
lemma physical_rounds_odd_quantumPool
    (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (firstBits secondBits physicalWidth : Nat) (largeWidth : 5 ≤ physicalWidth)
    (baseInput targetInput : CInputRef base (.unsignedWord physicalWidth))
    (storedModulus : CInputRef base (.unsignedWord (physicalWidth + 1)))
    (env : model.Environment) {sourceWidth : Nat} (sourceWord : BitVec sourceWidth)
    (encoding : UnitEncoding sourceWord.toNat (workspaceBits sourceWidth))
    (oddModulus : Member.OddModulus physicalWidth sourceWord.toNat)
    (sourceGenerator sourceTarget : Store base → (ZMod sourceWord.toNat)ˣ)
    (count : Nat) (results : Fin count → CWriteRef base (.bits (resultBits firstBits secondBits)))
    (stable : ∀ index (store : Store base),
      Member.CallerInput base physicalWidth baseInput targetInput storedModulus sourceWord
        (sourceGenerator store) (sourceTarget store) store →
      ∀ outcome : Outcome (registerParameters firstBits secondBits sourceWidth),
      let next := store.write (results index) (.bits outcome)
      Member.CallerInput base physicalWidth baseInput targetInput storedModulus sourceWord
        (sourceGenerator next) (sourceTarget next) next)
    {R : Register} {H : Type} [Fintype H]
    (incoming : State (context base empty firstBits secondBits physicalWidth) R
      (model.HiddenState × H))
    (seeded : BasisSeeded.Holds
      (preparedSeed base empty firstBits secondBits physicalWidth sourceWord.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      let store := parentStore base empty firstBits secondBits physicalWidth entry.1
      Member.CallerInput base physicalWidth baseInput targetInput storedModulus sourceWord
        (sourceGenerator store) (sourceTarget store) store) :
    let body := fun index => round base empty firstBits secondBits physicalWidth baseInput
      targetInput storedModulus (results index)
    let code := Circuit.forRange count body
    ∀ returned, 0 < ((code.execute env R incoming).block returned).mass →
      Circuit.projectedPool keepQuantum code returned.2.2.2 ≤
        count • roundOddQuantumPool firstBits secondBits physicalWidth := by
  cases physicalWidth with
  | zero => omega
  | succ prior =>
      exact range_supported_odd_pool base empty firstBits secondBits prior baseInput targetInput
        storedModulus sourceWord encoding sourceGenerator sourceTarget env largeWidth oddModulus
        count results stable incoming ⟨seeded, admitted⟩

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
