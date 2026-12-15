/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Support.Path
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.OddTime
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Sequence

/-! # Tight supported duration of the real sampled, packed and reloaded round -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

open Execution ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured

attribute [local instance] Classical.decEq

noncomputable section

/-- Actual binary reset and reload add two parallel quantum layers. -/
def roundOddQuantumTimeBound (m ell width : Nat) : Nat :=
  Member.programOddQuantumTimeBound m ell width + 2

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

private abbrev MemberBank := Stage.StageCtx caller noQuantum m ell (width + 1)

private lemma sampled_supported_time (environment : model.Environment) (large : 5 ≤ width + 1)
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
    (sampled caller noQuantum m ell (width + 1) generator target modulus result).quantumTime
      returned.2.2.2 ≤ Member.programOddQuantumTimeBound m ell (width + 1) := by
  let member := Member.program caller noQuantum m ell (width + 1) generator target modulus
  let packed := pack caller noQuantum m ell (width + 1) result
  obtain ⟨⟨observed, approved, same⟩, _⟩ :=
    Circuit.seq_path_support environment member packed incoming returned positive
  rw [sampled_time, ← same]
  exact Member.supported_block_odd_quantumTime caller noQuantum m ell width generator target
    modulus environment large Reference incoming admitted observed approved

/-- The same supported terminal round gets the tight member bound plus real parallel restart. -/
lemma round_supported_time (environment : model.Environment) (large : 5 ≤ width + 1)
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
    (round caller noQuantum m ell (width + 1) generator target modulus result).quantumTime
      returned.2.2.2 ≤ roundOddQuantumTimeBound m ell (width + 1) := by
  let active := sampled caller noQuantum m ell (width + 1) generator target modulus result
  let reset := restart caller noQuantum m ell (width + 1) modulus
  obtain ⟨⟨observed, approved, same⟩, _⟩ :=
    Circuit.seq_path_support environment active reset incoming returned positive
  have first := sampled_supported_time caller noQuantum m ell width generator target modulus
    result environment large incoming admitted observed approved
  have last := restart_time caller noQuantum m ell (width + 1) modulus returned.2.2.2.2
  let selected : (active.seq reset).Path := returned.2.2.2
  have left : active.quantumTime selected.1 ≤ programOddQuantumTimeBound m ell (width + 1) :=
    same ▸ first
  exact (Circuit.quantumTime_seq active reset selected.1 selected.2).trans_le
    (Nat.add_le_add left last)

section Range

variable {sourceWidth : Nat} (sourceWord : BitVec sourceWidth)
  (encoding : UnitEncoding sourceWord.toNat (workspaceBits sourceWidth))
  (generatorAt targetAt : Store caller → (ZMod sourceWord.toNat)ˣ)

private abbrev inputAllowed (store : Store caller) :=
  Member.CallerInput caller (width + 1) generator target modulus sourceWord
    (generatorAt store) (targetAt store) store

private abbrev readyForRound {Reference : Register} {History : Type} [Fintype History]
    (state : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History)) : Prop :=
  BasisSeeded.Holds (preparedSeed caller noQuantum m ell (width + 1) sourceWord.toNat) state ∧
    ∀ entry, 0 < (state.block entry).mass →
      inputAllowed caller width generator target modulus sourceWord generatorAt targetAt
        (parentStore caller noQuantum m ell (width + 1) entry.1)

include encoding in
/-- Every actual measured member of the native batch retains the tight supported time bound. -/
lemma range_supported_odd_time (environment : model.Environment) (large : 5 ≤ width + 1)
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
      code.quantumTime output.2.2.2 ≤ count * roundOddQuantumTimeBound m ell (width + 1) := by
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
      ∀ returned, 0 < (((body index).execute environment Reference state).block returned).mass →
        (body index).quantumTime returned.2.2.2 ≤
          roundOddQuantumTimeBound m ell (width + 1) := by
    intro returned positive
    apply round_supported_time caller noQuantum m ell width generator target modulus
      (results index) environment large state ?_ returned positive
    intro entry active
    have parentValue := (current.2 entry active).1
    have transport := round_parent_read caller noQuantum m ell width modulus entry.1
    have modulusValue := (congrArg CShape.Value.toNat transport).trans parentValue
    exact modulusValue.symm ▸ oddModulus
  exact Circuit.forRange_supported_quantumTime_le environment
    (@invariant) count body _ (@preserve) (@bounded) incoming ready

end Range

/-- The supported bound is stated at the physical width of the actual supplied bank. -/
lemma physical_rounds_odd_quantumTime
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
      code.quantumTime returned.2.2.2 ≤
        count * roundOddQuantumTimeBound firstBits secondBits physicalWidth := by
  cases physicalWidth with
  | zero => omega
  | succ prior =>
      exact range_supported_odd_time base empty firstBits secondBits prior baseInput targetInput
        storedModulus sourceWord encoding sourceGenerator sourceTarget env largeWidth oddModulus
        count results stable incoming ⟨seeded, admitted⟩


end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
