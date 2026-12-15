/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Algorithm.ClassicalOp.Input.Map
import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Classical.Composition.Range
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store
import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Core.Execution.Reference.Kernel
import all QuantumAlg.Core.Execution.State.Support
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Frame
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Probability

/-!
# Chronological actual members on one reusable physical bank

Every retained terminal write advances the original Store kernel. The
physical reset and paid reload establish the next member's seed, using the
modulus from the same live caller frame. The finite range retains arbitrary
reference density and the chronological sequence of result destinations.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

noncomputable section

open Execution
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private lemma oneRetained_mapInput {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) (key : StorageKey) (cell : CShape) (fresh : key ∉ ctx.keys) :
    input.underRetained key cell fresh =
      input.mapStorage (fun ref => ref.underRetained key cell fresh) := by
  induction input <;> simp only [CInputRef.underRetained, CInputRef.mapStorage, *]

private lemma retained_mapInput {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) (dimension : ℕ+) (count : Nat) :
    MeasurementCells.liftInput dimension input count =
      input.mapStorage (fun ref => measurementLiftStorage dimension ref count) := by
  induction count with
  | zero =>
      exact (CInputRef.input_mapStorage_id input).symm
  | succ count induction =>
      simp only [MeasurementCells.liftInput, oneRetained_mapInput, induction,
        ← CInputRef.input_mapStorage_compose, measurementLiftStorage]

private lemma owned_mapInput {ctx : RuntimeCtx .quantum} {shape : CShape}
    (input : CInputRef ctx shape) (key : StorageKey) {systemCount : Nat}
    (layout : QuantumLayout systemCount) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx) :
    input.underOwnedLayout key layout fresh disjoint =
      input.mapStorage (fun ref => ref.underOwnedLayout key layout fresh disjoint) := by
  induction input <;> simp only [CInputRef.underOwnedLayout, CInputRef.mapStorage, *]

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)

private abbrev MemberBank := context caller noQuantum m ell (width + 1)
private abbrev callerView := parentStore caller noQuantum m ell (width + 1)

/-- The actual nested input and the parent view read the same original typed operands. -/
lemma round_parent_read {shape : CShape} (input : CInputRef caller shape)
    (stored : Store (MemberBank caller noQuantum m ell width)) :
    stored.read (Stream.input caller noQuantum m ell (width + 1) input) =
      (callerView caller noQuantum m ell width stored).read input := by
  have alignment :
      Stream.input caller noQuantum m ell (width + 1) input =
        (parentTransport caller noQuantum m ell (width + 1)).liftInput input := by
    unfold Stream.input PreparationObservation.preparedInput
    simp only [retained_mapInput, owned_mapInput, ← CInputRef.input_mapStorage_compose,
      parentTransport, ClassicalWorkspace.Transport.liftInput]
    rfl
  rw [alignment]
  exact (parentTransport caller noQuantum m ell (width + 1)).workspaceTransport_restrict_readsAs
    stored input

variable (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2))) (environment : model.Environment)
  {wordWidth : Nat} (sourceModulus : BitVec wordWidth) [NeZero sourceModulus.toNat]
  (encoding : UnitEncoding sourceModulus.toNat (workspaceBits wordWidth))
  (generatorAt targetAt : Store caller → (ZMod sourceModulus.toNat)ˣ)

private abbrev inputDomain :=
  fun store => CallerInput caller (width + 1) generator target modulus sourceModulus
    (generatorAt store) (targetAt store) store

private abbrev terminalWritePreserves (result : CWriteRef caller (.bits (resultBits m ell))) :=
  ∀ store : Store caller,
    inputDomain caller width generator target modulus sourceModulus generatorAt targetAt store →
    ∀ outcome : Outcome (registerParameters m ell wordWidth),
      inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
        (store.write result (.bits outcome))

omit [NeZero sourceModulus.toNat] in
/-- Admission of the actual bank is equivalent to admission of the original caller reads. -/
lemma round_parent_admission (stored : Store (MemberBank caller noQuantum m ell width)) :
    MemberInput caller noQuantum m ell width generator target modulus sourceModulus
      (generatorAt (callerView caller noQuantum m ell width stored))
      (targetAt (callerView caller noQuantum m ell width stored)) stored ↔
      inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
        (callerView caller noQuantum m ell width stored) := by
  simp only [inputDomain, MemberInput, CallerInput,
    round_parent_read caller noQuantum m ell width]

variable (positive : 0 < sourceModulus.toNat) (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))

include encoding positive fitted in
/-- The actual completed round restores both the seed and the stored-input domain. -/
lemma actual_round_ready (result : CWriteRef caller (.bits (resultBits m ell)))
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
        (callerView caller noQuantum m ell width entry.1))
    (writable : terminalWritePreserves caller m ell width generator target modulus sourceModulus
      generatorAt targetAt result) :
    let next := (round caller noQuantum m ell (width + 1) generator target modulus result).execute
      environment Reference incoming
    BasisSeeded.Holds (preparedSeed caller noQuantum m ell
      (width + 1) sourceModulus.toNat) next ∧
      ∀ entry, 0 < (next.block entry).mass →
        inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
          (callerView caller noQuantum m ell width entry.1) := by
  let domain := inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
  let view := callerView caller noQuantum m ell width
  let first := sampled caller noQuantum m ell (width + 1) generator target modulus result
  let second := restart caller noQuantum m ell (width + 1) modulus
  let middle := first.execute environment Reference incoming
  let next := (round caller noQuantum m ell (width + 1) generator target modulus result).execute
    environment Reference incoming
  have supported := actual_round_support caller noQuantum m ell width generator target modulus
    result environment sourceModulus encoding positive fitted generatorAt targetAt incoming seeded
    (fun entry active => (round_parent_admission caller noQuantum m ell width generator target
      modulus sourceModulus generatorAt targetAt entry.1).mpr (admitted entry active))
    domain (fun entry active => writable (view entry.1) (admitted entry active))
  have middleSupport : ∀ entry, 0 < (middle.block entry).mass → domain (view entry.1) := by
    apply ExecutionState.supported_of_reference_zero middle (fun entry => domain (view entry.1))
    intro left right
    have restartLaw := round_parent_reference_after_sampled caller noQuantum m ell (width + 1)
      generator target modulus result environment Reference incoming
      (fun store => if domain store then 0 else 1) left right
    exact restartLaw.symm.trans (ExecutionState.referenceFiberSum_bad_eq_zero next
      (fun entry => domain (view entry.1)) supported left right)
  have loaded := actual_restart_seeded caller noQuantum m ell width modulus environment
    sourceModulus.toNat positive middle (fun entry active => by
      rw [round_parent_read caller noQuantum m ell width]
      exact (middleSupport entry active).1)
  have whole := BasisSeeded.seq first second environment
    (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming loaded
  exact ⟨whole, supported⟩

/-- The original one-member probability kernel writes exactly the indexed terminal. -/
def terminalWriteKernel (result : CWriteRef caller (.bits (resultBits m ell)))
    (weight : Store caller → ℂ) (store : Store caller) : ℂ :=
  ∑ outcome, weight (store.write result (.bits outcome)) *
    ((terminalDistribution m ell sourceModulus encoding
      (generatorAt store) (targetAt store) outcome).toReal : ℂ)

section Range

variable {bank parent : RuntimeCtx .quantum}
  (env : model.Environment) (seed : bank.register.Index)
  (view : Store bank → Store parent) (domain : Store parent → Prop)

private abbrev Admitted {R : Register} {H : Type} [Fintype H]
    (state : State bank R (model.HiddenState × H)) : Prop :=
  BasisSeeded.Holds seed state ∧
    ∀ entry, 0 < (state.block entry).mass → domain (view entry.1)

variable {R : Register}

private lemma range_ready (count : Nat) (steps : Fin count → Circuit model bank bank)
    (readyStep : ∀ index {H : Type} [Fintype H]
      (state : State bank R (model.HiddenState × H)), Admitted seed view domain state →
        Admitted seed view domain ((steps index).execute env R state))
    {H : Type} [Fintype H] (state : State bank R (model.HiddenState × H))
    (ready : Admitted seed view domain state) :
    Admitted seed view domain ((Circuit.forRange count steps).execute env R state) := by
  induction count generalizing H with
  | zero =>
      let tag := fun record : model.HiddenState × H => (record.1, (record.2, ()))
      have id := Circuit.execute_id_mapClassical (model := model) (allowAllocation := true)
        env R state
      have tagged :
          (Circuit.id (model := model) (allowAllocation := true) bank).execute env R state =
            state.mapHistory tag :=
        id.trans (ExecutionState.executionState_mapClassical_congr _ rfl)
      rw [Circuit.forRange, tagged]
      exact ⟨BasisSeeded.mapHistory seed state ready.1 tag,
        State.supported_store_mapHistory state tag (fun store => domain (view store)) ready.2⟩
  | succ count ih =>
      let head := steps 0
      let tail := Circuit.forRange count fun i => steps i.succ
      let middle := head.execute env R state
      let after := tail.execute env R middle
      have joined := ih (fun i => steps i.succ) (fun i => readyStep i.succ) middle
        (readyStep 0 state ready)
      change Admitted seed view domain ((head.seq tail).execute env R state)
      refine ⟨BasisSeeded.seq head tail env seed state joined.1, ?_⟩
      intro entry active
      rw [Circuit.execute_seq (environment := env) (Reference := R) head tail state] at active
      exact State.supported_store_mapHistory after
        (fun record => (record.1, (record.2.1.1, (record.2.1.2, record.2.2))))
        (fun store => domain (view store)) joined.2 entry active

private lemma range_reference (count : Nat) (steps : Fin count → Circuit model bank bank)
    (kernels : Fin count → (Store parent → ℂ) → Store parent → ℂ)
    (readyStep : ∀ index {H : Type} [Fintype H]
      (state : State bank R (model.HiddenState × H)), Admitted seed view domain state →
        Admitted seed view domain ((steps index).execute env R state))
    (stepLaw : ∀ index {H : Type} [Fintype H]
      (state : State bank R (model.HiddenState × H)), Admitted seed view domain state →
      ∀ (weight : Store parent → ℂ) (left right : R.Index),
        ExecutionState.referenceFiberSum ((steps index).execute env R state)
            (fun entry _ => weight (view entry.1)) left right =
          ExecutionState.referenceFiberSum state
            (fun entry _ => kernels index weight (view entry.1)) left right)
    {H : Type} [Fintype H] (state : State bank R (model.HiddenState × H))
    (ready : Admitted seed view domain state)
    (weight : Store parent → ℂ) (left right : R.Index) :
    ExecutionState.referenceFiberSum ((Circuit.forRange count steps).execute env R state)
        (fun entry _ => weight (view entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => Circuit.forRangeReferenceKernel count kernels weight (view entry.1))
        left right := by
  induction count generalizing H with
  | zero =>
      rw [Circuit.forRange, Circuit.forRangeReferenceKernel, Circuit.execute_id_mapClassical]
      exact ExecutionState.referenceFiberSum_mapClassical state
        (fun entry => (entry.1, (entry.2.1, (entry.2.2, ()))))
        (fun entry _ => weight (view entry.1)) left right
  | succ count ih =>
      let head := steps 0
      let tail := Circuit.forRange count fun i => steps i.succ
      let middle := head.execute env R state
      let tailWeight := Circuit.forRangeReferenceKernel count (fun i => kernels i.succ) weight
      have seq := Circuit.referenceFiberSum_execute_seq head tail env state
        (fun store => weight (view store)) left right
      have suffix := ih (fun i => steps i.succ) (fun i => kernels i.succ)
        (fun i => readyStep i.succ) (fun i => stepLaw i.succ) middle (readyStep 0 state ready)
      exact seq.trans (suffix.trans (stepLaw 0 state ready tailWeight left right))

end Range

include positive fitted in
/-- All actual rounds compose their source kernels in the original increasing index order. -/
lemma actual_rounds_reference_kernel (count : Nat)
    (results : Fin count → CWriteRef caller (.bits (resultBits m ell)))
    (writable : ∀ index, terminalWritePreserves caller m ell width generator target modulus
      sourceModulus generatorAt targetAt (results index))
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
        (callerView caller noQuantum m ell width entry.1))
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    let body := fun index => round caller noQuantum m ell (width + 1) generator target
      modulus (results index)
    let kernel := fun index => terminalWriteKernel caller m ell sourceModulus encoding
      generatorAt targetAt (results index)
    ExecutionState.referenceFiberSum
        ((Circuit.forRange count body).execute environment Reference incoming)
        (fun entry _ => weight (callerView caller noQuantum m ell width entry.1)) left right =
      ExecutionState.referenceFiberSum incoming
        (fun entry _ => Circuit.forRangeReferenceKernel count kernel weight
          (callerView caller noQuantum m ell width entry.1)) left right := by
  dsimp only
  let view := callerView caller noQuantum m ell width
  let domain := inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
  let seed := preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat
  let steps := fun i => round caller noQuantum m ell (width + 1) generator target modulus
    (results i)
  let kernels := fun i => terminalWriteKernel caller m ell sourceModulus encoding generatorAt
    targetAt (results i)
  have legal : ∀ i {H : Type} [Fintype H]
      (state : State (MemberBank caller noQuantum m ell width) Reference (model.HiddenState × H)),
      Admitted seed view domain state →
        Admitted seed view domain ((steps i).execute environment Reference state) := by
    intro i H fintypeHistory state ready
    exact actual_round_ready caller noQuantum m ell width generator target modulus
      environment sourceModulus encoding generatorAt targetAt positive fitted (results i)
      state ready.1 ready.2 (writable i)
  apply range_reference environment seed view domain count steps kernels legal _ incoming
    ⟨seeded, admitted⟩ weight left right
  intro i H instances state ready observe first last
  exact actual_round_parent_reference_kernel caller noQuantum m ell width generator target
    modulus (results i) environment sourceModulus encoding positive fitted
    generatorAt targetAt state ready.1
    (fun entry active => (round_parent_admission caller noQuantum m ell width generator target
      modulus sourceModulus generatorAt targetAt entry.1).mpr (ready.2 entry active))
    observe first last

include encoding positive fitted in
/-- The same complete finite range leaves its bank ready for the next batch. -/
lemma actual_rounds_ready (count : Nat)
    (results : Fin count → CWriteRef caller (.bits (resultBits m ell)))
    (writable : ∀ index, terminalWritePreserves caller m ell width generator target modulus
      sourceModulus generatorAt targetAt (results index))
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State (MemberBank caller noQuantum m ell width) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
        (callerView caller noQuantum m ell width entry.1)) :
    let body := fun index => round caller noQuantum m ell (width + 1) generator target
      modulus (results index)
    let next := (Circuit.forRange count body).execute environment Reference incoming
    BasisSeeded.Holds (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) next ∧
      ∀ entry, 0 < (next.block entry).mass →
        inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
          (callerView caller noQuantum m ell width entry.1) := by
  dsimp only
  let view := callerView caller noQuantum m ell width
  let domain := inputDomain caller width generator target modulus sourceModulus generatorAt targetAt
  let seed := preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat
  let steps := fun i => round caller noQuantum m ell (width + 1) generator target modulus
    (results i)
  exact range_ready environment seed view domain count steps
    (by
      intro i H fintypeHistory state ready
      exact actual_round_ready caller noQuantum m ell width generator target modulus
        environment sourceModulus encoding generatorAt targetAt positive fitted (results i)
        state ready.1 ready.2 (writable i))
    incoming ⟨seeded, admitted⟩

/-- The range law applies directly at the physical width used by the caller's stored operands. -/
lemma physical_rounds_reference_kernel
    (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (firstBits secondBits physicalWidth : Nat) (hasWire : 0 < physicalWidth)
    (baseInput targetInput : CInputRef base (.unsignedWord physicalWidth))
    (modulusInput : CInputRef base (.unsignedWord (physicalWidth + 1)))
    (env : model.Environment) {sourceWidth : Nat} (modulusWord : BitVec sourceWidth)
    (sourceEncoding : UnitEncoding modulusWord.toNat
      (workspaceBits sourceWidth))
    (modulusPositive : 0 < modulusWord.toNat) (modulusFits : modulusWord.toNat ≤ 2 ^ physicalWidth)
    (sourceGenerator sourceTarget : Store base → (ZMod modulusWord.toNat)ˣ)
    (count : Nat) (results : Fin count → CWriteRef base (.bits (resultBits firstBits secondBits)))
    (stable : ∀ index (store : Store base),
      CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
        (sourceGenerator store) (sourceTarget store) store →
      ∀ outcome : Outcome (registerParameters firstBits secondBits sourceWidth),
      let written := store.write (results index) (.bits outcome)
      CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
        (sourceGenerator written) (sourceTarget written) written)
    {R : Register} {H : Type} [Fintype H]
    (initial : State (context base empty firstBits secondBits physicalWidth) R
      (model.HiddenState × H))
    (canonical : BasisSeeded.Holds
      (preparedSeed base empty firstBits secondBits physicalWidth modulusWord.toNat) initial)
    (supported : ∀ entry, 0 < (initial.block entry).mass →
      let store := parentStore base empty firstBits secondBits physicalWidth entry.1
      CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
        (sourceGenerator store) (sourceTarget store) store)
    (observe : Store base → ℂ) (leftRef rightRef : R.Index) :
    let body := fun index => round base empty firstBits secondBits physicalWidth baseInput
      targetInput modulusInput (results index)
    let kernel := fun index => terminalWriteKernel base firstBits secondBits modulusWord
      sourceEncoding sourceGenerator sourceTarget (results index)
    ExecutionState.referenceFiberSum ((Circuit.forRange count body).execute env R initial)
        (fun entry _ => observe (parentStore base empty firstBits secondBits physicalWidth entry.1))
        leftRef rightRef =
      ExecutionState.referenceFiberSum initial (fun entry _ =>
        Circuit.forRangeReferenceKernel count kernel observe
          (parentStore base empty firstBits secondBits physicalWidth entry.1))
        leftRef rightRef := by
  let : NeZero modulusWord.toNat := ⟨Nat.ne_of_gt modulusPositive⟩
  cases physicalWidth with
  | zero => exact False.elim (Nat.not_lt_zero _ hasWire)
  | succ size =>
      exact actual_rounds_reference_kernel base empty firstBits secondBits size baseInput
        targetInput modulusInput env modulusWord sourceEncoding sourceGenerator sourceTarget
        modulusPositive modulusFits count results stable initial canonical supported observe
        leftRef rightRef

/-- The actual caller width preserves the seed and input domain through the complete range. -/
lemma physical_rounds_ready
    (base : RuntimeCtx .quantum) (empty : base.quantumWires = [])
    (firstBits secondBits physicalWidth : Nat) (hasWire : 0 < physicalWidth)
    (baseInput targetInput : CInputRef base (.unsignedWord physicalWidth))
    (modulusInput : CInputRef base (.unsignedWord (physicalWidth + 1)))
    (env : model.Environment) {sourceWidth : Nat} (modulusWord : BitVec sourceWidth)
    (sourceEncoding : UnitEncoding modulusWord.toNat (workspaceBits sourceWidth))
    (modulusPositive : 0 < modulusWord.toNat) (modulusFits : modulusWord.toNat ≤ 2 ^ physicalWidth)
    (sourceGenerator sourceTarget : Store base → (ZMod modulusWord.toNat)ˣ)
    (count : Nat) (results : Fin count → CWriteRef base (.bits (resultBits firstBits secondBits)))
    (stable : ∀ index (store : Store base),
      CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
        (sourceGenerator store) (sourceTarget store) store →
      ∀ outcome : Outcome (registerParameters firstBits secondBits sourceWidth),
      let written := store.write (results index) (.bits outcome)
      CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
        (sourceGenerator written) (sourceTarget written) written)
    {R : Register} {H : Type} [Fintype H]
    (initial : State (context base empty firstBits secondBits physicalWidth) R
      (model.HiddenState × H))
    (canonical : BasisSeeded.Holds
      (preparedSeed base empty firstBits secondBits physicalWidth modulusWord.toNat) initial)
    (supported : ∀ entry, 0 < (initial.block entry).mass →
      let store := parentStore base empty firstBits secondBits physicalWidth entry.1
      CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
        (sourceGenerator store) (sourceTarget store) store) :
    let body := fun index => round base empty firstBits secondBits physicalWidth baseInput
      targetInput modulusInput (results index)
    let final := (Circuit.forRange count body).execute env R initial
    BasisSeeded.Holds
      (preparedSeed base empty firstBits secondBits physicalWidth modulusWord.toNat) final ∧
      ∀ entry, 0 < (final.block entry).mass →
        let store := parentStore base empty firstBits secondBits physicalWidth entry.1
        CallerInput base physicalWidth baseInput targetInput modulusInput modulusWord
          (sourceGenerator store) (sourceTarget store) store := by
  let : NeZero modulusWord.toNat := ⟨Nat.ne_of_gt modulusPositive⟩
  cases physicalWidth with
  | zero => exact False.elim (Nat.not_lt_zero _ hasWire)
  | succ size =>
      exact actual_rounds_ready base empty firstBits secondBits size baseInput targetInput
        modulusInput env modulusWord sourceEncoding sourceGenerator sourceTarget
        modulusPositive modulusFits count results stable initial canonical supported

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
