/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.Support.Pool
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.ClassicalPool
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Events

/-! # Exact classical coordinates of the complete paid and restored measured range -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

open Execution ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

/-- All paid widths come from the original member, packing and modulus-dependent reload. -/
def roundClassicalBudget (m ell width : Nat) : ResourcePool model :=
  (Member.programClassicalBudget m ell width + ResourcePool.singleton (packingEvent m ell)) +
    ResourcePool.ofList (Preparation.seedClassicalTrace width)

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

private abbrev MemberBank := Stage.StageCtx caller noQuantum m ell (width + 1)

private lemma reset_classicalLedger_zero
    (path : (BankReset.code caller noQuantum m ell (width + 1)).Path) :
    classicalLedger ((BankReset.code caller noQuantum m ell (width + 1)).eventTrace path) =
      0 := by
  let code := BankReset.code caller noQuantum m ell (width + 1)
  have resource := BankReset.measuredBankReset_events caller noQuantum m ell (width + 1) path
  have bounded := Circuit.projectedPool_le_filter keepClassical code path _ resource
  have empty : (BankReset.eventBudget (width + 1)).filter
      (fun event => keepClassical event = true) = 0 := by
    apply Multiset.ext.mpr
    intro event
    rw [Multiset.count_filter]
    change (if keepClassical event = true then
      ResourcePool.count event (BankReset.eventBudget (width + 1)) else 0) = 0
    cases event <;> simp [BankReset.eventBudget, keepClassical]
  exact le_antisymm (bounded.trans_eq empty) zero_le

private lemma seed_filter_classical (width : Nat) :
    (Preparation.seedEventBudget width).filter (fun event => keepClassical event = true) =
      ResourcePool.ofList (Preparation.seedClassicalTrace width) := by
  rw [Preparation.seedEventBudget, Multiset.filter_add]
  rfl

private lemma seed_classicalLedger_le
    (path : (Preparation.seedProgram (width + 1)
      (context_wires caller noQuantum m ell (width + 1))
      (Stream.input caller noQuantum m ell (width + 1) modulus)).Path) :
    let wires := context_wires caller noQuantum m ell (width + 1)
    let input := Stream.input caller noQuantum m ell (width + 1) modulus
    classicalLedger ((Preparation.seedProgram (width + 1) wires input).eventTrace path) ≤
      ResourcePool.ofList (Preparation.seedClassicalTrace (width + 1)) := by
  dsimp only
  let wires := context_wires caller noQuantum m ell (width + 1)
  let input := Stream.input caller noQuantum m ell (width + 1) modulus
  let code := Preparation.seedProgram (width + 1) wires input
  have bound := Circuit.projectedPool_le_filter keepClassical code path _
    (Preparation.seedProgram_pool_le (width + 1) wires input path)
  exact bound.trans_eq (seed_filter_classical (width + 1))

/-- The same supported recorded round pays the precise independent classical allowance. -/
lemma round_supported_classicalLedger_le (environment : model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (returned : Store (MemberBank caller noQuantum m ell width) × (model.HiddenState × (History ×
      (round caller noQuantum m ell (width + 1) generator target modulus result).Path)))
    (positive : 0 < (((round caller noQuantum m ell (width + 1) generator target modulus
      result).execute environment Reference incoming).block returned).mass) :
    classicalLedger ((round caller noQuantum m ell (width + 1) generator target modulus
      result).eventTrace returned.2.2.2) ≤ roundClassicalBudget m ell (width + 1) := by
  let active := sampled caller noQuantum m ell (width + 1) generator target modulus result
  let reset := restart caller noQuantum m ell (width + 1) modulus
  let member := Member.program caller noQuantum m ell (width + 1) generator target modulus
  let packed := pack caller noQuantum m ell (width + 1) result
  obtain ⟨⟨observed, massObserved, paths⟩, _⟩ :=
    Circuit.seq_path_support environment active reset incoming returned positive
  obtain ⟨⟨measured, massMeasured, memberPath⟩, _⟩ :=
    Circuit.seq_path_support environment member packed incoming observed massObserved
  have first := Member.supported_block_classicalLedger_le caller noQuantum m ell width generator
    target modulus environment Reference incoming measured massMeasured
  have same : measured.2.2.2 = returned.2.2.2.1.1 :=
    memberPath.trans (congrArg Prod.fst paths)
  have resetZero := reset_classicalLedger_zero caller noQuantum m ell width returned.2.2.2.2.1
  have reload := seed_classicalLedger_le caller noQuantum m ell width modulus returned.2.2.2.2.2
  rw [round_trace, classicalLedger_append, classicalLedger_append, classicalLedger_append,
    ← same, resetZero, zero_add]
  exact add_le_add (add_le_add first le_rfl) reload

/-- The full measured range counts the actual paid operations at each retained coordinate. -/
lemma range_supported_classicalLedger_le (environment : model.Environment)
    (count : Nat) (results : Fin count → CWriteRef caller (.bits (resultBits m ell)))
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History)) :
    let body := fun index =>
      round caller noQuantum m ell (width + 1) generator target modulus (results index)
    let code := Circuit.forRange count body
    ∀ returned, 0 < ((code.execute environment Reference incoming).block returned).mass →
      classicalLedger (code.eventTrace returned.2.2.2) ≤
        count • roundClassicalBudget m ell (width + 1) := by
  dsimp only
  let body := fun index =>
    round caller noQuantum m ell (width + 1) generator target modulus (results index)
  intro returned positive
  exact Circuit.forRange_supported_projectedPool_le environment keepClassical
    (fun {_} [_] _ => True) count body (roundClassicalBudget m ell (width + 1))
    (fun _ {_} [_] _ _ => True.intro)
    (fun index {_} [_] initial _ observed active =>
      round_supported_classicalLedger_le caller noQuantum m ell width generator target modulus
        (results index) environment initial observed active)
    incoming True.intro returned positive

/-- Physical capacity is the width of the actual supplied sampled bank. -/
lemma physical_rounds_classicalLedger_le
    (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (firstBits secondBits physicalWidth : Nat) (positiveWidth : 0 < physicalWidth)
    (baseInput targetInput : CInputRef base (.unsignedWord physicalWidth))
    (storedModulus : CInputRef base (.unsignedWord (physicalWidth + 1)))
    (environment : model.Environment)
    (count : Nat) (results : Fin count → CWriteRef base (.bits (resultBits firstBits secondBits)))
    {R : Register} {H : Type} [Fintype H]
    (incoming : State (context base empty firstBits secondBits physicalWidth) R
      (model.HiddenState × H)) :
    let body := fun index => round base empty firstBits secondBits physicalWidth baseInput
      targetInput storedModulus (results index)
    let code := Circuit.forRange count body
    ∀ returned, 0 < ((code.execute environment R incoming).block returned).mass →
      classicalLedger (code.eventTrace returned.2.2.2) ≤
        count • roundClassicalBudget firstBits secondBits physicalWidth := by
  cases physicalWidth with
  | zero => omega
  | succ prior =>
      exact range_supported_classicalLedger_le base empty firstBits secondBits prior baseInput
        targetInput storedModulus environment count results incoming

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
