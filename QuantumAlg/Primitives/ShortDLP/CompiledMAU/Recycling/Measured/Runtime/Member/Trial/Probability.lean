/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded.Allocation
import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Core.Execution.Reference.Probability
import all QuantumAlg.Core.Execution.Reference.Probability.Kernel
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Prepared
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Observation

/-!
# The standalone runtime trial has the original ShortDLP terminal law

Paid preparation, both streams, and native terminal packing belong to the
same execution. Weighted parent observations preserve every original
reference entry, and the actual output manifest exposes the source PMF.
-/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

noncomputable section

open Execution
open ShortDLP.CompiledMAU.Recycling.Measured
open MAU.Multiplication.Gidney.Measured
open scoped BigOperators

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord (width + 1)))
  (modulus : CInputRef caller (.unsignedWord (width + 2)))
  (result : CWriteRef caller (.bits (resultBits m ell))) (environment : model.Environment)
  {wordWidth : Nat} (sourceModulus : BitVec wordWidth) [NeZero sourceModulus.toNat]
  (encoding : UnitEncoding sourceModulus.toNat (workspaceBits wordWidth))

private def terminalDistribution (unit targetUnit : (ZMod sourceModulus.toNat)ˣ) :
    PMF (Outcome (registerParameters m ell wordWidth)) :=
  (measurement (registerParameters m ell wordWidth)).outcomePMF
    (BornProbability.evolvedState encoding unit targetUnit)

private lemma packed_member_store_weight (unit targetUnit : (ZMod sourceModulus.toNat)ˣ)
    (weight : Store caller → ℂ) (store : Store (context caller noQuantum m ell (width + 1))) :
    memberStoreWeight caller noQuantum m ell width sourceModulus unit targetUnit
        (fun written => weight
          (packedParentObservation caller noQuantum m ell (width + 1) result written)) store =
      ∑ outcome, weight ((parentStore caller noQuantum m ell (width + 1) store).write
          result (.bits outcome)) *
        ((terminalDistribution m ell sourceModulus encoding unit targetUnit outcome).toReal :
          ℂ) := by
  unfold memberStoreWeight
  let terminal := measuredMemberTerminalEquiv m ell wordWidth
  let coefficient (outcome : Outcome (registerParameters m ell wordWidth)) :=
    weight ((parentStore caller noQuantum m ell (width + 1) store).write result (.bits outcome)) *
      ((terminalDistribution m ell sourceModulus encoding unit targetUnit outcome).toReal : ℂ)
  calc
    _ = ∑ tag : MemberReadouts m ell, coefficient (terminal tag) := by
      apply Finset.sum_congr rfl
      intro tag _
      have packed : Packing.packedReadoutValue m ell (memberReadoutValue m ell tag) =
          .bits (terminal tag) :=
        measuredPackedReadout_terminal caller noQuantum m ell (width + 1) store tag
      unfold packedParentObservation
      dsimp only
      rw [memberReadoutStore_parentStore,
        memberReadoutStore_resultRead, packed,
        memberFourierWeight_ideal m ell wordWidth sourceModulus unit targetUnit encoding]
      rfl
    _ = _ := Equiv.sum_comp terminal coefficient

variable (positive : 0 < sourceModulus.toNat) (fitted : sourceModulus.toNat ≤ 2 ^ (width + 1))
  (generatorAt targetAt : Store caller → (ZMod sourceModulus.toNat)ˣ)
  {Reference : Register} {History : Type} [Fintype History]
  (state : State caller Reference (model.HiddenState × History))
  (legal : ∀ entry, 0 < (state.block entry).mass →
    CallerInput caller (width + 1) generator target modulus sourceModulus
      (generatorAt entry.1) (targetAt entry.1) entry.1)

include positive fitted legal in
/-- The paid packed terminal changes exactly its original caller cell in the source kernel. -/
lemma actual_trial_parent_reference_kernel (weight : Store caller → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((program caller noQuantum m ell (width + 1) generator target modulus result).execute
          environment Reference state)
        (fun entry _ => weight (parentStore caller noQuantum m ell (width + 1) entry.1))
        left right =
      ExecutionState.referenceFiberSum state (fun entry _ =>
        ∑ outcome, weight (entry.1.write result (.bits outcome)) *
          ((terminalDistribution m ell sourceModulus encoding (generatorAt entry.1)
            (targetAt entry.1) outcome).toReal : ℂ)) left right := by
  let bankWeight := fun written =>
    weight (packedParentObservation caller noQuantum m ell (width + 1) result written)
  have packed := program_parent_reference_after_member caller noQuantum m ell (width + 1)
    generator target modulus result environment Reference state weight left right
  have kernel := actual_prepared_reference_kernel caller noQuantum m ell width generator target
    modulus environment sourceModulus positive fitted generatorAt targetAt state legal
    bankWeight left right
  refine packed.trans (kernel.trans ?_)
  apply congrArg (fun integral => ExecutionState.referenceFiberSum state integral left right)
  funext entry _
  have coefficient := packed_member_store_weight caller noQuantum m ell width result
    sourceModulus encoding (generatorAt entry.1) (targetAt entry.1) weight
    (PreparationObservation.preparedStore caller noQuantum m ell (width + 1) entry.1)
  exact coefficient.trans (by rw [PreparationObservation.preparedStore_parentStore])

private lemma sampled_parent_reference_after_member
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((sampled caller noQuantum m ell (width + 1) generator target modulus result).execute
        environment Reference incoming)
      (fun entry _ => weight (parentStore caller noQuantum m ell (width + 1) entry.1)) left right =
    ExecutionState.referenceFiberSum
      ((Member.program caller noQuantum m ell (width + 1) generator target modulus).execute
        environment Reference incoming)
      (fun entry _ => weight (packedParentObservation caller noQuantum m ell
        (width + 1) result entry.1)) left right := by
  let code := Member.program caller noQuantum m ell (width + 1) generator target modulus
  let afterMember := code.execute environment Reference incoming
  let packCode := pack caller noQuantum m ell (width + 1) result
  have sequence := Circuit.referenceFiberSum_execute_seq code packCode environment incoming
    (weight ∘ parentStore caller noQuantum m ell (width + 1)) left right
  have packed := Packing.measuredPacking_parent_referenceFiberSum caller noQuantum m ell
    (width + 1) result environment afterMember weight left right
  exact sequence.trans packed

private lemma referenceFiberSum_label_congr {Label : Type} [Fintype Label]
    {R Ref : Register} (state : ExecutionState Label (Register.prod R Ref))
    (first second : Label → ℂ) (same : ∀ entry, first entry = second entry)
    (left right : Ref.Index) :
    ExecutionState.referenceFiberSum state (fun entry _ => first entry) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => second entry) left right :=
  ExecutionState.referenceFiberSum_congr_on_positive state _ _
    (fun entry _ _ => same entry) left right

private lemma referenceFiberSum_label_zero {Label : Type} [Fintype Label]
    {R Ref : Register} (state : ExecutionState Label (Register.prod R Ref))
    (weight : Label → ℂ)
    (same : ∀ entry, 0 < (state.block entry).mass → weight entry = 0)
    (left right : Ref.Index) :
    ExecutionState.referenceFiberSum state (fun entry _ => weight entry) left right = 0 := by
  refine (ExecutionState.referenceFiberSum_congr_on_positive state _ (fun _ _ => 0)
    (fun entry active _ => same entry active) left right).trans ?_
  simp only [ExecutionState.referenceFiberSum, zero_mul, Finset.sum_const_zero]

private lemma member_terminal_reference_integral
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum incoming (fun entry _ =>
      let parent := parentStore caller noQuantum m ell (width + 1) entry.1
      memberStoreWeight caller noQuantum m ell width sourceModulus (generatorAt parent)
        (targetAt parent)
        (fun store => weight
          (packedParentObservation caller noQuantum m ell (width + 1) result store)) entry.1)
      left right =
      ExecutionState.referenceFiberSum incoming (fun entry _ =>
        ∑ outcome,
          weight ((parentStore caller noQuantum m ell (width + 1) entry.1).write
            result (.bits outcome)) *
          ((terminalDistribution m ell sourceModulus encoding
            (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
            (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) outcome).toReal :
              ℂ)) left right := by
  apply referenceFiberSum_label_congr
  intro entry
  exact packed_member_store_weight caller noQuantum m ell width result sourceModulus encoding
    (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
    (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) weight entry.1

include positive fitted in
private lemma sampled_parent_reference_kernel
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
        (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) entry.1)
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((sampled caller noQuantum m ell (width + 1) generator target modulus result).execute
        environment Reference incoming)
      (fun entry _ => weight (parentStore caller noQuantum m ell (width + 1) entry.1)) left right =
      ExecutionState.referenceFiberSum incoming (fun entry _ =>
        ∑ outcome,
          weight ((parentStore caller noQuantum m ell (width + 1) entry.1).write
            result (.bits outcome)) *
          ((terminalDistribution m ell sourceModulus encoding
            (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
            (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) outcome).toReal :
              ℂ)) left right := by
  let bank := context caller noQuantum m ell (width + 1)
  let parent : Store bank → Store caller := parentStore caller noQuantum m ell (width + 1)
  let liftedGenerator (store : Store bank) := generatorAt (parent store)
  let liftedTarget (store : Store bank) := targetAt (parent store)
  let packedObserve (store : Store bank) :=
    weight (packedParentObservation caller noQuantum m ell (width + 1) result store)
  have packed := sampled_parent_reference_after_member caller noQuantum m ell width generator
    target modulus result environment incoming weight left right
  have kernel := Member.actual_seeded_reference_kernel caller noQuantum m ell width
    generator target modulus environment sourceModulus positive fitted liftedGenerator liftedTarget
    (Reference := Reference) (History := History) incoming seeded admitted packedObserve left right
  have observed := member_terminal_reference_integral caller noQuantum m ell width result
    sourceModulus encoding generatorAt targetAt incoming weight left right
  exact packed.trans (kernel.trans observed)

include positive fitted in
/-- One actual restart round uses the same original law on the existing seeded bank. -/
lemma actual_round_parent_reference_kernel
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
        (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) entry.1)
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((round caller noQuantum m ell (width + 1) generator target modulus result).execute
          environment Reference incoming)
        (fun entry _ => weight (parentStore caller noQuantum m ell (width + 1) entry.1))
        left right =
      ExecutionState.referenceFiberSum incoming (fun entry _ =>
        ∑ outcome,
          weight ((parentStore caller noQuantum m ell (width + 1) entry.1).write
            result (.bits outcome)) *
          ((terminalDistribution m ell sourceModulus encoding
            (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
            (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) outcome).toReal :
              ℂ)) left right := by
  have restarted := round_parent_reference_after_sampled caller noQuantum m ell (width + 1)
    generator target modulus result environment Reference incoming weight left right
  have sampledKernel := sampled_parent_reference_kernel caller noQuantum m ell width generator
    target modulus result environment sourceModulus encoding positive fitted generatorAt targetAt
    incoming seeded admitted weight left right
  exact restarted.trans sampledKernel

include encoding positive fitted in
/-- The actual continuation supports only parent Stores after the original terminal write. -/
lemma actual_round_support
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed caller noQuantum m ell (width + 1) sourceModulus.toNat) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      MemberInput caller noQuantum m ell width generator target modulus sourceModulus
        (generatorAt (parentStore caller noQuantum m ell (width + 1) entry.1))
        (targetAt (parentStore caller noQuantum m ell (width + 1) entry.1)) entry.1)
    (domain : Store caller → Prop)
    (preserved : ∀ entry, 0 < (incoming.block entry).mass →
      ∀ outcome : Outcome (registerParameters m ell wordWidth),
        domain ((parentStore caller noQuantum m ell (width + 1) entry.1).write
          result (.bits outcome))) :
    let following :=
      (round caller noQuantum m ell (width + 1) generator target modulus result).execute
        environment Reference incoming
    ∀ entry, 0 < (following.block entry).mass →
      domain (parentStore caller noQuantum m ell (width + 1) entry.1) := by
  let following :=
    (round caller noQuantum m ell (width + 1) generator target modulus result).execute
      environment Reference incoming
  let weight := fun store => if domain store then (0 : ℂ) else 1
  apply ExecutionState.supported_of_reference_zero following
    (fun entry => domain (parentStore caller noQuantum m ell (width + 1) entry.1))
  intro left right
  have actual := actual_round_parent_reference_kernel caller noQuantum m ell width generator
    target modulus result environment sourceModulus encoding positive fitted generatorAt targetAt
    incoming seeded admitted weight left right
  refine actual.trans (referenceFiberSum_label_zero incoming _ ?_ left right)
  intro entry active
  apply Finset.sum_eq_zero
  intro outcome _
  have selected := preserved entry active outcome
  change (if domain ((parentStore caller noQuantum m ell (width + 1) entry.1).write
    result (.bits outcome)) then (0 : ℂ) else 1) * _ = 0
  rw [ite_eq_left selected, zero_mul]

private lemma reset_supported_modulus (N : Nat)
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (supported : ∀ entry, 0 < (incoming.block entry).mass →
      (entry.1.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat = N) :
    let reset := (BankReset.code caller noQuantum m ell (width + 1)).execute
      environment Reference incoming
    ∀ entry, 0 < (reset.block entry).mass →
      (entry.1.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat = N := by
  intro reset
  let ctx := context caller noQuantum m ell (width + 1)
  let input := Stream.input caller noQuantum m ell (width + 1) modulus
  let allowed := fun store : Store ctx => (store.read input).toNat = N
  apply ExecutionState.supported_of_reference_zero reset (fun entry => allowed entry.1)
  intro left right
  have preserved := BankReset.measuredBankReset_referenceFiberSum
    (environment := environment) caller noQuantum m ell (width + 1) incoming
    (fun store => if allowed store then 0 else 1) left right
  exact preserved.trans (ExecutionState.referenceFiberSum_bad_eq_zero incoming
    (fun entry => allowed entry.1) supported left right)

private abbrev paidReload :=
  Preparation.seedProgram (width + 1) (context_wires caller noQuantum m ell (width + 1))
    (Stream.input caller noQuantum m ell (width + 1) modulus)

private lemma paid_reload_after_reset (N : Nat) (nonzero : 0 < N)
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (supported : ∀ entry, 0 < (incoming.block entry).mass →
      (entry.1.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat = N) :
    let reset := (BankReset.code caller noQuantum m ell (width + 1)).execute
      environment Reference incoming
    BasisSeeded.Holds (preparedSeed caller noQuantum m ell (width + 1) N)
      ((paidReload caller noQuantum m ell width modulus).execute environment Reference reset) := by
  intro reset
  let wires := context_wires caller noQuantum m ell (width + 1)
  let input := Stream.input caller noQuantum m ell (width + 1) modulus
  have resetLegal := reset_supported_modulus caller noQuantum m ell width modulus environment N
    incoming supported
  have zero := BankReset.measuredBankReset_seeded (environment := environment)
    caller noQuantum m ell (width + 1) incoming
  have physicalZero := Preparation.runtime_seed_basis_zero caller noQuantum m ell (width + 1)
  have initial : BasisSeeded.Holds (Preparation.seedBasis (width + 1) wires 0) reset :=
    physicalZero.symm ▸ zero
  have reseeded := Preparation.seedProgram_positive_seeded width N nonzero wires input
    environment Reference reset resetLegal initial
  have physical := Preparation.runtime_seed_basis_prepared caller noQuantum m ell (width + 1) N
  exact physical ▸ reseeded

/-- The actual reset and paid reload establish the next seed from the live modulus. -/
lemma actual_restart_seeded (N : Nat) (nonzero : 0 < N)
    (incoming : State (context caller noQuantum m ell (width + 1)) Reference
      (model.HiddenState × History))
    (supported : ∀ entry, 0 < (incoming.block entry).mass →
      (entry.1.read (Stream.input caller noQuantum m ell (width + 1) modulus)).toNat = N) :
    BasisSeeded.Holds (preparedSeed caller noQuantum m ell (width + 1) N)
      ((restart caller noQuantum m ell (width + 1) modulus).execute
        environment Reference incoming) :=
  BasisSeeded.seq (BankReset.code caller noQuantum m ell (width + 1))
    (paidReload caller noQuantum m ell width modulus) environment
    (preparedSeed caller noQuantum m ell (width + 1) N) incoming
    (paid_reload_after_reset caller noQuantum m ell width modulus environment N nonzero
      incoming supported)

/-- Decode the actual packed bit-shaped output into the original output type. -/
private def terminalValue (value : CShape.Value (.bits (resultBits m ell))) :
    Outcome (registerParameters m ell wordWidth) :=
  match value with
  | .bits terminal => terminal

private def packedTerminalEvent (outcome : Outcome (registerParameters m ell wordWidth))
    (store : Store caller) : ℂ :=
  if terminalValue m ell (wordWidth := wordWidth)
    (store.read (.storage result.toCStorageRef)) = outcome then 1 else 0

private lemma packed_terminal_event_sum (outcome : Outcome (registerParameters m ell wordWidth))
    (store : Store caller) (coefficient : Outcome (registerParameters m ell wordWidth) → ℂ) :
    (∑ terminal, packedTerminalEvent caller m ell result outcome
      (store.write result (.bits terminal)) * coefficient terminal) = coefficient outcome := by
  simp only [packedTerminalEvent, Store.read_write_same, terminalValue, ite_mul, one_mul,
    zero_mul]
  exact Fintype.sum_ite_eq' outcome coefficient

include positive fitted legal in
private lemma observed_trial_terminal_fiber
    (outcome : Outcome (registerParameters m ell wordWidth)) (left right : Reference.Index) :
    let trial := run caller noQuantum m ell (width + 1) generator target modulus result
    let output := trial.code.execute environment Reference state
    ExecutionState.referenceFiberSum output (fun entry _ =>
      if terminalValue m ell (wordWidth := wordWidth) (trial.output.eval entry.1) = outcome
        then 1 else 0) left right =
    ExecutionState.referenceFiberSum state (fun entry _ =>
      ((terminalDistribution m ell sourceModulus encoding (generatorAt entry.1)
        (targetAt entry.1) outcome).toReal : ℂ)) left right := by
  intro trial output
  let ctx := context caller noQuantum m ell (width + 1)
  let event := packedTerminalEvent caller m ell result outcome
  let read (entry : Store ctx × (model.HiddenState × (History × trial.code.Path))) :=
    terminalValue m ell (wordWidth := wordWidth) (trial.output.eval entry.1)
  have manifested : (fun entry (_ : ctx.register.Index) =>
        if read entry = outcome then (1 : ℂ) else 0) =
        (fun entry _ => event (parentStore caller noQuantum m ell (width + 1) entry.1)) := by
    funext entry _
    have readEq : trial.output.eval entry.1 =
        (parentStore caller noQuantum m ell (width + 1) entry.1).read
          (.storage result.toCStorageRef) :=
      (measuredParentStore_read caller noQuantum m ell (width + 1) entry.1
        result.toCStorageRef).symm
    let terminalEvent (value : CShape.Value (.bits (resultBits m ell))) : ℂ :=
      if terminalValue m ell (wordWidth := wordWidth) value = outcome then 1 else 0
    exact (congrArg terminalEvent readEq).trans (Execution.ite_decisions _ _ _ _)
  have observed := actual_trial_parent_reference_kernel caller noQuantum m ell width generator
    target modulus result environment sourceModulus encoding positive fitted generatorAt targetAt
    state legal event left right
  refine (congrArg (fun coefficient => ExecutionState.referenceFiberSum output coefficient
    left right) manifested).trans (observed.trans ?_)
  apply congrArg (fun integral => ExecutionState.referenceFiberSum state integral left right)
  funext entry _
  exact packed_terminal_event_sum caller m ell result outcome entry.1 (fun candidate =>
    ((terminalDistribution m ell sourceModulus encoding (generatorAt entry.1)
      (targetAt entry.1) candidate).toReal : ℂ))

include positive fitted legal in
/-- The actual trial law conditions the original terminal PMF on the originating Store. -/
lemma actual_trial_terminal_pmf (normalized : state.IsNormalized) :
    let trial := run caller noQuantum m ell (width + 1) generator target modulus result
    let output := trial.code.execute environment Reference state
    let outputNormalized : output.IsNormalized :=
      (trial.code.execute_mass environment Reference state).trans normalized
    (output.toPMF outputNormalized).map (fun entry =>
      terminalValue m ell (wordWidth := wordWidth) (trial.output.eval entry.1)) =
      (state.toPMF normalized).bind (fun entry =>
        terminalDistribution m ell sourceModulus encoding (generatorAt entry.1)
          (targetAt entry.1)) := by
  intro trial output outputNormalized
  let ctx := context caller noQuantum m ell (width + 1)
  let read (entry : Store ctx × (model.HiddenState × (History × trial.code.Path))) :=
    terminalValue m ell (wordWidth := wordWidth) (trial.output.eval entry.1)
  let kernel (entry : Store caller × (model.HiddenState × History)) :=
    terminalDistribution m ell sourceModulus encoding (generatorAt entry.1) (targetAt entry.1)
  have observed := observed_trial_terminal_fiber caller noQuantum m ell width generator target
    modulus result environment sourceModulus encoding positive fitted generatorAt targetAt
    (Reference := Reference) (History := History) state legal
  refine ExecutionState.toPMF_map_eq_bind_of_referenceFiberSum
    (R := caller.register) (Reference := Reference) (S := ctx.register) state output normalized
    outputNormalized read kernel ?_
  intro outcome left right
  refine Eq.trans ?_ (observed outcome left right)
  apply congrArg (fun coefficient => ExecutionState.referenceFiberSum output coefficient
    left right)
  funext entry _
  exact Execution.ite_decisions _ _ _ _

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
