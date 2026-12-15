/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.OutputLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.PositiveLaw
import all
QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Retry.Native.Empty.State
import all QuantumAlg.Core.Execution.State.Readout
import all QuantumAlg.Core.Execution.State.Requirement
import all QuantumAlg.Core.Execution.SelectionAll.Reference

/-!
# Complete output-conditioned physical seed and external Reference state

The actual complete measured program ends in its physical reload seed.
Its proved full-reference output law fixes each real optional-output block,
including zero-mass blocks, jointly with the entire original Reference.
The independent target does not depend on an execution or its probability
[EH17, source.tex:878-966; G25, main.tex:199-295,354-360].
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

variable [configuration : Configuration]
variable {environment : Model.Environment}

open Execution EkeraHastadStyle.Canonical

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)

/-- Every positive optional output has the independent full physical seed/Reference target. -/
private def positiveStateRequirement (laterCount : Nat) :
    StateRequirement base (bankContext base noQuantum N (laterCount + 1)) :=
  .jointReference Finset.univ
    (.read (.storage (bankWrite noQuantum N (laterCount + 1)
      (Recycling.ClassicalFrame.selectedRef (operandContext base N) N
        (laterCount + 1))).toCStorageRef))
    (fun Reference input _ => .mixed
      (DensityOperator.observeSelectionWithReference
        (bankContext base noQuantum N (laterCount + 1)).quantumLayout Finset.univ Reference
        (BasisReference.target (memberSeed base noQuantum N (laterCount + 1))
          input.state.referenceMarginal))
      ((DensityOperator.observeSelectionWithReference_mass
        (bankContext base noQuantum N (laterCount + 1)).quantumLayout Finset.univ Reference
        (BasisReference.target (memberSeed base noQuantum N (laterCount + 1))
          input.state.referenceMarginal)).trans
        (BasisReference.target_normalized (memberSeed base noQuantum N (laterCount + 1))
          input.state.referenceMarginal
          ((ExecutionState.referenceMarginal_mass input.state).trans input.normalized))))

/-- Zero batches preserve the original joint state; positive batches restore the whole bank. -/
def stateRequirement : (count : Nat) → StateRequirement base (outputContext base noQuantum N count)
  | 0 => NativeFiniteRetry.zeroStateRequirement base N
  | laterCount + 1 => positiveStateRequirement base noQuantum N laterCount

private abbrev Bank (count : Nat) := bankContext base noQuantum N count

private abbrev preparedRows (laterCount : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (stored : Store (Bank base noQuantum N (laterCount + 1))) : Prop :=
  let count := laterCount + 1
  batchInputDomain base N count modulus 0 (callerView base noQuantum N count stored) ∧
    Source.DrawAgreement N specification (storedSample base N count 0)
      (sampledParameter base N count 0) (callerView base noQuantum N count stored)

/-- Supported execution after the first measured batch uses the original modulus. -/
private lemma first_batch_ready
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (laterCount : Nat) (env : Model.Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (prepared : State (Bank base noQuantum N (laterCount + 1)) Reference (Model.HiddenState × H))
    (canonical : BasisSeeded.Holds (memberSeed base noQuantum N (laterCount + 1)) prepared)
    (admitted : ∀ entry, 0 < (prepared.block entry).mass →
      preparedRows base noQuantum N laterCount modulus specification entry.1) :
    ReadyAfterPrefix env prepared (memberSeed base noQuantum N (laterCount + 1))
      (bankModulus base noQuantum N modulus (laterCount + 1))
      (membersAndRecover base noQuantum N modulus specification (laterCount + 1) 0) :=
  (members_recover_contract base noQuantum N modulus specification (laterCount + 1) 0
    env (Reference := Reference) (History := H) prepared canonical
    (fun entry active => admitted entry active)).1

/-- Subsequent actual batches and the real final selector preserve the same physical seed. -/
private lemma later_selected_seeded
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (laterCount : Nat) (env : Model.Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (incoming : State (Bank base noQuantum N (laterCount + 1)) Reference (Model.HiddenState × H))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N (laterCount + 1)) incoming)
    (admitted : ∀ entry, 0 < (incoming.block entry).mass →
      bankModulus base noQuantum N modulus (laterCount + 1) entry.1) :
    let count := laterCount + 1
    let body := fun index : Fin laterCount =>
      nextBatch base noQuantum N modulus specification count index.succ
    let later := Circuit.forRange laterCount body
    BasisSeeded.Holds (memberSeed base noQuantum N count)
      ((later.seq (select base noQuantum N count)).execute env Reference incoming) := by
  dsimp only
  let count := laterCount + 1
  let bank := Bank base noQuantum N count
  let seed := memberSeed base noQuantum N count
  let body := fun index : Fin laterCount =>
    nextBatch base noQuantum N modulus specification count index.succ
  let later : Circuit Model bank bank := Circuit.forRange laterCount body
  let choose : Circuit Model bank bank := select base noQuantum N count
  let afterLater := later.execute env Reference incoming
  have laws := later_batches_contract base noQuantum N modulus specification count env
    laterCount (fun index => index.succ) incoming seeded admitted
  have laterSeed : BasisSeeded.Holds seed afterLater := laws.1.1
  have chosenSeed : BasisSeeded.Holds seed (choose.execute env Reference afterLater) :=
    Program.rsaMeasuredParent_select_seeded (environment := env)
      (operandContext base N) (operand_noQuantum base noQuantum N) N count
      seed afterLater laterSeed
  exact BasisSeeded.seq later choose env seed incoming chosenSeed

private def ReachesSeed {pre post : RuntimeCtx .quantum}
    (code : Circuit Model pre post) (env : Model.Environment) {Reference : Register}
    {H : Type} [Fintype H] (incoming : State pre Reference (Model.HiddenState × H))
    (seed : post.register.Index) : Prop :=
  BasisSeeded.Holds seed (code.execute env Reference incoming)

private lemma seeded_after_ready
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (laterCount : Nat) (env : Model.Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (prepared : State (Bank base noQuantum N (laterCount + 1)) Reference (Model.HiddenState × H))
    (first : Circuit Model (Bank base noQuantum N (laterCount + 1))
      (Bank base noQuantum N (laterCount + 1)))
    (ready : ReadyAfterPrefix env prepared (memberSeed base noQuantum N (laterCount + 1))
      (bankModulus base noQuantum N modulus (laterCount + 1)) first) :
    let count := laterCount + 1
    let body := fun index : Fin laterCount =>
      nextBatch base noQuantum N modulus specification count index.succ
    let next := (Circuit.forRange laterCount body).seq (select base noQuantum N count)
    ReachesSeed (first.seq next) env prepared (memberSeed base noQuantum N count) := by
  dsimp only
  let count := laterCount + 1
  let bank := Bank base noQuantum N count
  let body := fun index : Fin laterCount =>
    nextBatch base noQuantum N modulus specification count index.succ
  let next : Circuit Model bank bank :=
    (Circuit.forRange laterCount body).seq (select base noQuantum N count)
  let afterFirst := first.execute env Reference prepared
  let seed := memberSeed base noQuantum N count
  have tail : ReachesSeed next env afterFirst seed :=
    later_selected_seeded base noQuantum N modulus specification laterCount env
      (Reference := Reference) (H := H × first.Path) afterFirst ready.1 ready.2
  exact BasisSeeded.seq first next env seed prepared tail

private lemma after_preparation_seeded
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (laterCount : Nat) (env : Model.Environment)
    {Reference : Register} {H : Type} [Fintype H]
    (prepared : State (Bank base noQuantum N (laterCount + 1)) Reference (Model.HiddenState × H))
    (canonical : BasisSeeded.Holds (memberSeed base noQuantum N (laterCount + 1)) prepared)
    (admitted : ∀ entry, 0 < (prepared.block entry).mass →
      preparedRows base noQuantum N laterCount modulus specification entry.1) :
    ReachesSeed (fromFirstMember base noQuantum N modulus specification laterCount) env prepared
      (memberSeed base noQuantum N (laterCount + 1)) :=
  seeded_after_ready base noQuantum N modulus specification laterCount env prepared
    (membersAndRecover base noQuantum N modulus specification (laterCount + 1) 0)
    (first_batch_ready base noQuantum N modulus specification laterCount env
      prepared canonical admitted)

/-- The actual positive program reloads the bank after the last original member and keeps it. -/
private lemma positive_code_seeded
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (laterCount : Nat) (env : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (incoming : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (incoming.block entry).mass → (entry.1.read modulus).toNat = N) :
    BasisSeeded.Holds (memberSeed base noQuantum N (laterCount + 1))
      ((positiveRun base noQuantum N modulus specification laterCount).code.execute
        env Reference incoming) := by
  let bank := Bank base noQuantum N (laterCount + 1)
  let initialCode : Circuit Model base bank := firstMemberPrefix base noQuantum N modulus laterCount
  let continuation : Circuit Model bank bank :=
    fromFirstMember base noQuantum N modulus specification laterCount
  let prepared := initialCode.execute env Reference incoming
  let seed := memberSeed base noQuantum N (laterCount + 1)
  have setup := firstMemberPrefix_ready base noQuantum N modulus specification laterCount
    env incoming admitted
  have downstream : BasisSeeded.Holds seed (continuation.execute env Reference prepared) :=
    after_preparation_seeded base noQuantum N modulus specification laterCount env
      prepared setup.1 setup.2
  change BasisSeeded.Holds seed ((initialCode.seq continuation).execute env Reference incoming)
  exact BasisSeeded.seq initialCode continuation env seed incoming downstream

/-- Actual stored output blocks retain the whole original Reference beside the physical seed. -/
lemma positive_output_statePromise
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (laterCount : Nat)
    {Reference : Register} (input : OracleInput .empty base Reference)
    (admitted : ∀ entry, 0 < (input.state.block entry).mass → (entry.1.read modulus).toNat = N)
    (value : (LatticeBatchRecoveryOutput.OutputShape N).Value) :
    (StatePromise.mixed
      (BasisReference.target (memberSeed base noQuantum N (laterCount + 1))
        input.caller.state.referenceMarginal)
      (BasisReference.target_normalized (memberSeed base noQuantum N (laterCount + 1))
        input.caller.state.referenceMarginal
        ((ExecutionState.referenceMarginal_mass input.caller.state).trans
          input.caller.normalized))).Holds
      ((((positiveRun base noQuantum N modulus specification laterCount).finalState environment
        Reference input.state).mapClassical
          (positiveRun base noQuantum N modulus specification laterCount).output.eval).block
      value) := by
  let program := positiveRun base noQuantum N modulus specification laterCount
  let seed := memberSeed base noQuantum N (laterCount + 1)
  let distribution := Program.Probability.outputDistribution specification (laterCount + 1)
  let lift := fun entry : Store base × Model.HiddenState => (entry.1, (entry.2, entry.1))
  have replica_admitted (entry : Store base × (Model.HiddenState × Store base))
      (active : 0 < ((input.state.mapClassical lift).block entry).mass) :
      (entry.1.read modulus).toNat = N := by
    obtain ⟨original, same, supported⟩ :=
      (ExecutionState.mapClassical_block_mass_pos_iff input.state lift entry).mp active
    rw [← congrArg Prod.fst same]
    exact admitted original supported
  apply AlgorithmRun.basisReference_readout_of_entries program environment input seed value
    (distribution value).toReal
  intro left right leftRef rightRef
  exact BasisSeeded.readout_entry_of_reference input.state
    (program.execute environment Reference input.state) seed
    (positive_code_seeded base noQuantum N modulus specification laterCount environment
      (input.state.mapClassical (fun entry => (entry.1, (entry.2, entry.1))))
      (fun entry active => replica_admitted entry active))
    program.output.eval distribution
    (fun weight first second =>
      positive_output_reference base noQuantum N modulus specification laterCount environment
        input.state admitted weight first second)
    value left right leftRef rightRef

/-- The complete actual run satisfies the independent joint state requirement at every count. -/
lemma stateRequirement_holds
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (specification : Input N) (count : Nat)
    {Reference : Register} (input : OracleInput .empty base Reference)
    (admitted : ∀ entry, 0 < (input.state.block entry).mass → (entry.1.read modulus).toNat = N) :
    (stateRequirement base noQuantum N count).Holds input.caller
      ((run base noQuantum N modulus specification count).finalState environment Reference
        input.state) := by
  cases count with
  | zero => exact NativeFiniteRetry.zero_stateRequirement_holds base N input
  | succ laterCount =>
      intro value
      exact StatePromise.mixed_fullSelection
        (bankContext base noQuantum N (laterCount + 1)).quantumLayout Reference
        (BasisReference.target (memberSeed base noQuantum N (laterCount + 1))
          input.caller.state.referenceMarginal)
        (BasisReference.target_normalized (memberSeed base noQuantum N (laterCount + 1))
          input.caller.state.referenceMarginal
          ((ExecutionState.referenceMarginal_mass input.caller.state).trans
            input.caller.normalized))
        ((((positiveRun base noQuantum N modulus specification laterCount).finalState environment
          Reference input.state).mapClassical
            (positiveRun base noQuantum N modulus specification laterCount).output.eval).block
      value)
        (positive_output_statePromise (environment := environment)
          base noQuantum N modulus specification laterCount input admitted value)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
