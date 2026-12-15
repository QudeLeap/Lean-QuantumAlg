/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Born
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Initialization
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Setup
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all QuantumAlg.Core.Execution.Reference.Admission
import all QuantumAlg.Core.Execution.Reference.Kernel
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Probability
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.Sequence

/-!
# Original RSA member probabilities on the actual runtime frame

Each complete sampled parameter has the original terminal law at the
original precision. In the retained classical frame the surviving source
kernel writes the same indexed packed destination as the executed member.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP ShortDLP.CompiledMAU ShortDLP.CompiledMAU.Recycling.Measured
open scoped BigOperators

attribute [local instance] Classical.decEq
local instance (p : Prop) : Decidable p := Classical.propDecidable p

private abbrev sourceEncoding {N : Nat} (input : Input N) :
    UnitEncoding (modulusWord N).toNat (workspaceBits (arithmeticBits N)) :=
  unitEncoding (arithmeticBits N) (modulusWord N).toNat
    (by rw [measuredRSA_modulusWord_toNat]; exact input.modulus_gt_one)
    (by rw [measuredRSA_modulusWord_toNat]; exact modulus_lt_arithmeticCapacity N)

private lemma source_geometry {N : Nat} (input : Input N) :
    0 < arithmeticBits N ∧ 0 < (modulusWord N).toNat ∧
      (modulusWord N).toNat ≤ 2 ^ arithmeticBits N := by
  rw [measuredRSA_modulusWord_toNat]
  exact ⟨lt_of_lt_of_le (by decide : 0 < 2) (measuredRSA_arithmeticBits_atLeastTwo input),
    Nat.zero_lt_of_lt input.modulus_gt_one, Nat.le_of_lt (modulus_lt_arithmeticCapacity N)⟩

/-- The runtime member reads the same original conditional RSA terminal distribution. -/
lemma runtime_terminalDistribution_source {N : Nat} (input : Input N)
    (parameter : (ParameterShape N).Value) :
    ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.terminalDistribution
        (shortLogBits N) (tradeoffBits N) (modulusWord N) (sourceEncoding input)
        (parameterGenerator N parameter) (parameterTargetWord N parameter) =
      selectedOutcomePMF parameter := by
  let : NeZero (modulusWord N).toNat := ⟨by
    rw [measuredRSA_modulusWord_toNat]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt input.modulus_gt_one)⟩
  let distribution :=
    ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.terminalDistribution
      (shortLogBits N) (tradeoffBits N) (modulusWord N) (sourceEncoding input)
      (parameterGenerator N parameter) (parameterTargetWord N parameter)
  let terminal := measuredMemberTerminalEquiv (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
  apply PMF.ext
  intro value
  let selected := terminal.symm value
  let frequencies := measuredMemberFrequencies (shortLogBits N) (tradeoffBits N) selected
  have matched : measuredMemberTerminalEquiv (shortLogBits N) (tradeoffBits N)
      (arithmeticBits N) selected = value := terminal.apply_symm_apply value
  have old := measuredRSA_memberBornWeight input parameter selected
  have new := memberFourierWeight_ideal (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (modulusWord N) (parameterGenerator N parameter) (parameterTargetWord N parameter)
    (sourceEncoding input) frequencies.1 frequencies.2
  have born : memberFourierWeight (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
      (modulusWord N) (parameterGenerator N parameter) (parameterTargetWord N parameter)
      frequencies.1 frequencies.2 = (distribution value).toReal := by
    rw [measuredMemberTerminalEquiv_apply] at matched
    change (BornProbability.shortDLPMeasurementOutcome
      (registerParameters (shortLogBits N) (tradeoffBits N) (arithmeticBits N))
      (prodEquiv (frequencies.1, frequencies.2))) = value at matched
    rw [matched] at new
    exact new
  rw [matched] at old
  have same : (distribution value).toReal = (selectedOutcomePMF parameter value).toReal :=
    born.symm.trans old
  change distribution value = selectedOutcomePMF parameter value
  rw [← ENNReal.ofReal_toReal (distribution.apply_ne_top value),
    ← ENNReal.ofReal_toReal ((selectedOutcomePMF parameter).apply_ne_top value), same]

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (N : Nat) (input : Input N)
  (count : Nat) (batch : Fin count)

private abbrev storedParameter := FirstAccepted.cellRead
  (Recycling.ClassicalFrame.parameterRef (operandContext base N) N count batch)

private abbrev packedDestination (row : Fin membersPerBatch) :=
  Recycling.ClassicalFrame.packedRef (operandContext base N) N count batch row

private abbrev generatorAt (stored : Store (callerContext base N count)) :=
  parameterGenerator N (stored.read (storedParameter base N count batch))

private abbrev targetAt (stored : Store (callerContext base N count)) :=
  parameterTargetWord N (stored.read (storedParameter base N count batch))

/-- The original member weight writes the same chronological packed row. -/
def sourceMemberKernel (row : Fin membersPerBatch) (weight : Store (callerContext base N count) → ℂ)
    (stored : Store (callerContext base N count)) : ℂ :=
  ∑ terminal : Fin (measurementBits N) → Bool,
    ((selectedOutcomePMF (stored.read (storedParameter base N count batch))
        terminal).toReal : ℂ) *
      weight (stored.write (packedDestination base N count batch row) (.bits terminal))

/-- Every actual packed destination carries exactly the original source member weight. -/
lemma runtime_member_kernel_source (row : Fin membersPerBatch)
    (weight : Store (callerContext base N count) → ℂ)
    (stored : Store (callerContext base N count)) :
    ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.terminalWriteKernel
        (callerContext base N count) (shortLogBits N) (tradeoffBits N) (modulusWord N)
        (sourceEncoding input) (generatorAt base N count batch) (targetAt base N count batch)
        (packedDestination base N count batch row) weight stored =
      sourceMemberKernel base N count batch row weight stored := by
  unfold ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.terminalWriteKernel
    sourceMemberKernel
  rw [runtime_terminalDistribution_source input]
  apply Finset.sum_congr rfl
  intro terminal _
  exact mul_comm _ _

variable (noQuantum : base.quantumWires = [])
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

open ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member (CallerInput)

private abbrev parent := parentStore (callerContext base N count)
  (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

/-- A real packed terminal write preserves the operands and this batch's sampled parameter. -/
lemma members_input_after_write (row : Fin membersPerBatch)
    (stored : Store (callerContext base N count))
    (admitted : batchInputDomain base N count modulus batch stored)
    (terminal : Fin (measurementBits N) → Bool) :
    batchInputDomain base N count modulus batch
      (stored.write (packedDestination base N count batch row) (.bits terminal)) := by
  obtain ⟨keptModulus, keptGenerator, keptTarget, keptParameter⟩ :=
    member_write_reads base N count modulus batch row stored (.bits terminal)
  dsimp only [batchInputDomain, CallerInput, batchParameter] at admitted ⊢
  let after := stored.write (packedDestination base N count batch row) (.bits terminal)
  let cells := frameCells base N count
  have generator :
      after.read (FirstAccepted.cellRead cells.generator) =
        stored.read (FirstAccepted.cellRead cells.generator) := keptGenerator
  have target :
      after.read (FirstAccepted.cellRead cells.target) =
        stored.read (FirstAccepted.cellRead cells.target) := keptTarget
  have parameter :
      after.read (FirstAccepted.cellRead (parameterRef base N count batch)) =
        stored.read (FirstAccepted.cellRead (parameterRef base N count batch)) := keptParameter
  rw [keptModulus, generator, target, parameter]
  exact admitted

include input in
/-- The real batch member loop has exactly the original chronological conditional kernel. -/
lemma actual_members_reference_kernel (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (before : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds
      (preparedSeed (callerContext base N count) (caller_noQuantum base noQuantum N count)
        (shortLogBits N) (tradeoffBits N) (arithmeticBits N) (modulusWord N).toNat) before)
    (admitted : ∀ entry, 0 < (before.block entry).mass →
      batchInputDomain base N count modulus batch (parent base N count noQuantum entry.1))
    (weight : Store (callerContext base N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((members base noQuantum N modulus count batch).execute environment Reference before)
        (fun entry _ => weight (parent base N count noQuantum entry.1)) left right =
      ExecutionState.referenceFiberSum before
        (fun entry _ => Circuit.forRangeReferenceKernel membersPerBatch
          (sourceMemberKernel base N count batch) weight (parent base N count noQuantum entry.1))
        left right := by
  let cells := frameCells base N count
  obtain ⟨physicalWidth, positive, fitted⟩ := source_geometry input
  have actual :=
    ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.physical_rounds_reference_kernel
      (callerContext base N count) (caller_noQuantum base noQuantum N count)
      (shortLogBits N) (tradeoffBits N) (arithmeticBits N) physicalWidth
      (FirstAccepted.cellRead cells.generator) (FirstAccepted.cellRead cells.target)
      (frameModulus N count modulus) environment (modulusWord N) (sourceEncoding input)
      positive fitted (generatorAt base N count batch) (targetAt base N count batch)
      membersPerBatch (packedDestination base N count batch)
      (members_input_after_write base N count batch modulus) before seeded admitted weight
      left right
  have original :
      (fun index => ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.terminalWriteKernel
        (callerContext base N count) (shortLogBits N) (tradeoffBits N) (modulusWord N)
        (sourceEncoding input) (generatorAt base N count batch) (targetAt base N count batch)
        (packedDestination base N count batch index)) =
      sourceMemberKernel base N count batch := by
    funext index observe store
    exact runtime_member_kernel_source base N input count batch index observe store
  dsimp only at actual
  rw [original] at actual
  exact actual

include input in
/-- The last member leaves the bank and every stored input ready for actual recovery. -/
lemma actual_members_ready (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (before : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) before)
    (admitted : ∀ entry, 0 < (before.block entry).mass →
      batchInputDomain base N count modulus batch (parent base N count noQuantum entry.1)) :
    let after := (members base noQuantum N modulus count batch).execute
      environment Reference before
    BasisSeeded.Holds (memberSeed base noQuantum N count) after ∧
      ∀ entry, 0 < (after.block entry).mass →
        batchInputDomain base N count modulus batch (parent base N count noQuantum entry.1) := by
  let cells := frameCells base N count
  obtain ⟨physicalWidth, positive, fitted⟩ := source_geometry input
  exact ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.physical_rounds_ready
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) physicalWidth
    (FirstAccepted.cellRead cells.generator) (FirstAccepted.cellRead cells.target)
    (frameModulus N count modulus) environment (modulusWord N) (sourceEncoding input)
    positive fitted (generatorAt base N count batch) (targetAt base N count batch)
    membersPerBatch (packedDestination base N count batch)
    (members_input_after_write base N count batch modulus) before seeded admitted

omit configuration in
private lemma range_kernel_preserves_zero {ctx : RuntimeCtx .quantum}
    (domain : Store ctx → Prop) (count : Nat)
    (steps : Fin count → (Store ctx → ℂ) → Store ctx → ℂ)
    (closed : ∀ index (observe : Store ctx → ℂ),
      (∀ store, domain store → observe store = 0) →
      ∀ store, domain store → steps index observe store = 0)
    (weight : Store ctx → ℂ) (empty : ∀ store, domain store → weight store = 0) :
    ∀ store, domain store → Circuit.forRangeReferenceKernel count steps weight store = 0 := by
  induction count with
  | zero => exact empty
  | succ count previous =>
      exact closed 0 _ (previous (fun row => steps row.succ) (fun row => closed row.succ))

private abbrev sourceAgreement (stored : Store (callerContext base N count)) :=
  Source.DrawAgreement N input (storedSample base N count batch)
    (storedParameter base N count batch) stored

private lemma packed_preserves_agreement (row : Fin membersPerBatch)
    (store : Store (callerContext base N count)) (agrees : sourceAgreement base N input count
      batch store) (terminal : Fin (measurementBits N) → Bool) :
    sourceAgreement base N input count batch
      (store.write (packedDestination base N count batch row) (.bits terminal)) := by
  have parameterFree := Recycling.ClassicalFrame.rsaRecyclingFrame_packed_parameter_separate
    (operandContext base N) N count batch batch row
  have parameter := Store.read_write_other store (packedDestination base N count batch row)
    (parameterRef base N count batch).toCStorageRef (.bits terminal) parameterFree
  have different := Recycling.ClassicalFrame.rsaRecyclingFrame_packed_sample_separate
    (operandContext base N) N count batch batch row
  have source := Store.read_write_other store (packedDestination base N count batch row)
    (sampleRef base N count batch).toCStorageRef (.bits terminal) different
  dsimp only [sourceAgreement, Source.DrawAgreement, Source.chosenSample] at agrees ⊢
  let after := store.write (packedDestination base N count batch row) (.bits terminal)
  have parameterRead :
      after.read (storedParameter base N count batch) =
        store.read (storedParameter base N count batch) := parameter
  have sampleRead :
      after.read (storedSample base N count batch) = store.read (storedSample base N count batch) :=
    source
  rw [parameterRead, sampleRead]
  exact agrees

/-- The completed actual member loop still carries the same decoded sample for recovery. -/
lemma actual_members_source_agreement (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (before : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) before)
    (admitted : ∀ entry, 0 < (before.block entry).mass →
      batchInputDomain base N count modulus batch (parent base N count noQuantum entry.1))
    (agrees : ∀ entry, 0 < (before.block entry).mass →
      sourceAgreement base N input count batch (parent base N count noQuantum entry.1)) :
    let after := (members base noQuantum N modulus count batch).execute
      environment Reference before
    ∀ entry, 0 < (after.block entry).mass →
      sourceAgreement base N input count batch (parent base N count noQuantum entry.1) := by
  let domain := sourceAgreement base N input count batch
  let view := parent base N count noQuantum
  let final := (members base noQuantum N modulus count batch).execute environment Reference before
  let weight := fun stored => if domain stored then (0 : ℂ) else 1
  apply ExecutionState.supported_of_reference_zero final (fun entry => domain (view entry.1))
  intro left right
  have actual := actual_members_reference_kernel base N input count batch noQuantum modulus
    environment before seeded admitted weight left right
  have closed (row : Fin membersPerBatch) (observe : Store (callerContext base N count) → ℂ)
      (zeroObs : ∀ store, domain store → observe store = 0)
      (store : Store (callerContext base N count)) (valid : domain store) :
      sourceMemberKernel base N count batch row observe store = 0 := by
    unfold sourceMemberKernel
    apply Finset.sum_eq_zero
    intro terminal _
    rw [zeroObs _ (packed_preserves_agreement base N input count batch row
      store valid terminal), mul_zero]
  have empty := range_kernel_preserves_zero domain membersPerBatch
    (sourceMemberKernel base N count batch) closed weight (fun store valid => ite_eq_left valid)
  refine actual.trans ?_
  refine (ExecutionState.referenceFiberSum_congr_on_positive before _ (fun _ _ => 0) ?_
    left right).trans ?_
  · intro entry active _
    exact empty (view entry.1) (agrees entry active)
  · simp only [ExecutionState.referenceFiberSum, zero_mul, Finset.sum_const_zero]

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
