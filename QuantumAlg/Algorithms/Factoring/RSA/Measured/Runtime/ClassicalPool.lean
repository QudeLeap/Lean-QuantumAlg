/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Resources
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.MemberLaw
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch.Law
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source.Events
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime.Resources
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial.ClassicalPool

/-! # Finite classical event coordinates of the actual complete measured RSA run -/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime
open MAU.Addition.Gidney.Measured.Runtime.Reduction

noncomputable section

private structure SupportedLedger {pre post : RuntimeCtx .quantum} (code : Circuit Model pre post)
    (environment : Model.Environment) (budget : ResourcePool Model) : Prop where
  holds : ∀ {Reference : Register} {History : Type} [Fintype History]
    (incoming : State pre Reference (Model.HiddenState × History))
    (result : Store post × (Model.HiddenState × (History × code.Path))),
    0 < ((code.execute environment Reference incoming).block result).mass →
      classicalLedger (code.eventTrace result.2.2.2) ≤ budget

private lemma SupportedLedger.seq {pre mid post : RuntimeCtx .quantum}
    (environment : Model.Environment)
    (first : Circuit Model pre mid) (last : Circuit Model mid post)
    {left right : ResourcePool Model}
    (firstBound : SupportedLedger first environment left)
    (lastBound : SupportedLedger last environment right) :
    SupportedLedger (first.seq last) environment (left + right) := by
  constructor
  intro Reference History _ incoming result positive
  obtain ⟨⟨before, beforePositive, firstPath⟩, after, afterPositive, lastPath⟩ :=
    Circuit.seq_path_support environment first last incoming result positive
  have a := firstBound.holds incoming before beforePositive
  have b := lastBound.holds (first.execute environment Reference incoming) after afterPositive
  change classicalLedger (first.eventTrace result.2.2.2.1 ++ last.eventTrace result.2.2.2.2) ≤ _
  rw [classicalLedger_append, ← firstPath, ← lastPath]
  exact add_le_add a b

private lemma SupportedLedger.ofBound {pre post : RuntimeCtx .quantum}
    (environment : Model.Environment) (code : Circuit Model pre post) (budget : ResourcePool Model)
    (bounded : ∀ path, code.resourcePool path ≤ budget) :
    SupportedLedger code environment budget := by
  constructor
  intro Reference History _ incoming result _
  exact classicalLedger_le_pool _ _ (bounded result.2.2.2)

private def batchMembersClassicalBudget
    {batchExtra : Nat} [Configuration batchExtra] (N : Nat) : ResourcePool Model :=
  membersPerBatch • Member.Trial.roundClassicalBudget
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N)

variable {batchExtra : Nat} [configuration : Configuration batchExtra]

private def batchRecoveryClassicalBudget (N : Nat) : ResourcePool Model :=
  LatticeFixedBatchRecoveryMachine.runtimeEventEnvelope (model := Model) N
    (arithmeticBits N + 1) Configuration.additionalMembers

private def selectionClassicalBudget (N count : Nat) : ResourcePool Model :=
  FirstAccepted.Direct.Optional.Allocation.eventEnvelope Model (modulusBits N) count

private def preparationClassicalBudget (N : Nat) : ResourcePool Model :=
  ResourcePool.ofList (Preparation.seedClassicalTrace (arithmeticBits N))

private def activeBatchClassicalBudget (N : Nat) : ResourcePool Model :=
  batchMembersClassicalBudget N + batchRecoveryClassicalBudget N

private def completeBatchClassicalBudget (N : Nat) : ResourcePool Model :=
  Source.drawEnvelope N + (Trial.setupEnvelope N + activeBatchClassicalBudget N)

/-- Original chronology bounds the exact native opcode pool, including all paid input loaders. -/
def runClassicalBudget (N : Nat) : Nat → ResourcePool Model
  | 0 => 0
  | later + 1 => preparationClassicalBudget N +
      ((later + 1) • completeBatchClassicalBudget N + selectionClassicalBudget N (later + 1))

omit configuration in
private lemma compose_classical_budgets (later : Nat)
    (draw preparation setup active selection : ResourcePool Model) :
    (0 + (draw + (preparation + setup))) +
        (active + (later • (draw + (setup + active)) + selection)) =
      preparation + ((later + 1) • (draw + (setup + active)) + selection) := by
  rw [succ_nsmul, zero_add]
  ac_rfl

private lemma positive_classical_total (N later : Nat) :
    (0 + (Source.drawEnvelope N + (preparationClassicalBudget N + Trial.setupEnvelope N))) +
        (activeBatchClassicalBudget N +
          (later • completeBatchClassicalBudget N + selectionClassicalBudget N (later + 1))) =
      runClassicalBudget N (later + 1) :=
  compose_classical_budgets later (Source.drawEnvelope N) (preparationClassicalBudget N)
    (Trial.setupEnvelope N) (activeBatchClassicalBudget N) (selectionClassicalBudget N (later + 1))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
  (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (environment : Model.Environment)

private lemma members_classical (wide : 0 < arithmeticBits N) (count : Nat) (batch : Fin count) :
    SupportedLedger (members base noQuantum N modulus count batch) environment
      (batchMembersClassicalBudget N) := by
  constructor
  intro Reference History _ incoming result positive
  let cells := frameCells base N count
  exact Member.Trial.physical_rounds_classicalLedger_le
    (callerContext base N count) (caller_noQuantum base noQuantum N count)
    (shortLogBits N) (tradeoffBits N) (arithmeticBits N) wide
    (FirstAccepted.cellRead cells.generator) (FirstAccepted.cellRead cells.target)
    (frameModulus N count modulus) environment membersPerBatch
    (packedDestination base N count batch) incoming result positive

private lemma recover_classical (specification : Input N) (count : Nat) (batch : Fin count) :
    SupportedLedger (recover base noQuantum N modulus specification count batch) environment
      (batchRecoveryClassicalBudget N) :=
  SupportedLedger.ofBound environment _ _ (LatticeFixedBatchRecoveryMachine.runtimeInto_pool_le
    specification _ _ _ _)

private lemma active_classical (wide : 0 < arithmeticBits N) (specification : Input N)
    (count : Nat) (batch : Fin count) :
    SupportedLedger (membersAndRecover base noQuantum N modulus specification count batch)
      environment (activeBatchClassicalBudget N) := by
  let sample := members base noQuantum N modulus count batch
  let recovery := recover base noQuantum N modulus specification count batch
  let combined := sample.seq recovery
  have actual : membersAndRecover base noQuantum N modulus specification count batch = combined :=
    rfl
  have sampled : SupportedLedger sample environment (batchMembersClassicalBudget N) :=
    members_classical base noQuantum N modulus environment wide count batch
  have recovered : SupportedLedger recovery environment (batchRecoveryClassicalBudget N) :=
    recover_classical base noQuantum N modulus environment specification count batch
  have bounded : SupportedLedger combined environment (activeBatchClassicalBudget N) :=
    SupportedLedger.seq environment sample recovery sampled recovered
  exact actual.symm ▸ bounded

private lemma later_classical (wide : 0 < arithmeticBits N) (specification : Input N)
    (count : Nat) (batch : Fin count) :
    SupportedLedger (nextBatch base noQuantum N modulus specification count batch) environment
      (completeBatchClassicalBudget N) := by
  let draw := nextSource base noQuantum N modulus count batch
  let setup := setupBatch base noQuantum N modulus count batch
  let measure := membersAndRecover base noQuantum N modulus specification count batch
  have drawn : SupportedLedger draw environment (Source.drawEnvelope N) :=
    SupportedLedger.ofBound environment draw _ (fun path => Source.draw_pool_le N _ _ _ path)
  have prepared : SupportedLedger setup environment (Trial.setupEnvelope N) :=
    SupportedLedger.ofBound environment setup _
      (setupBatch_pool_le base noQuantum N modulus count batch)
  have observed : SupportedLedger measure environment (activeBatchClassicalBudget N) :=
    active_classical base noQuantum N modulus environment wide specification count batch
  exact SupportedLedger.seq environment draw (setup.seq measure) drawn
    (SupportedLedger.seq environment setup measure prepared observed)

private lemma preparation_classical (count : Nat) :
    SupportedLedger (prepareBank base noQuantum N modulus count) environment
      (preparationClassicalBudget N) := by
  constructor
  intro Reference History _ incoming result positive
  let frame := callerContext base N count
  let noWires := caller_noQuantum base noQuantum N count
  let width := arithmeticBits N
  let input := frameModulus N count modulus
  let code := Preparation.runtimePrepare frame noWires (shortLogBits N) (tradeoffBits N) width input
  have bound := Circuit.projectedPool_le_filter keepClassical code result.2.2.2 _
    (Preparation.runtimePrepare_pool_le frame noWires _ _ width input result.2.2.2)
  have onlyPaid :
      (Preparation.runtimePrepareEventBudget width).filter
        (fun event => keepClassical event = true) = preparationClassicalBudget N := by
    apply Multiset.ext.mpr
    intro event
    rw [Multiset.count_filter]
    change (if keepClassical event = true then
      ResourcePool.count event (Preparation.runtimePrepareEventBudget width) else 0) =
        ResourcePool.count event (preparationClassicalBudget N)
    cases event <;> simp [Preparation.runtimePrepareEventBudget, Preparation.seedEventBudget,
      Preparation.seedClassicalTrace, preparationClassicalBudget, keepClassical, width]
  exact bound.trans_eq onlyPaid

private lemma initial_classical (later : Nat) :
    SupportedLedger (firstMemberPrefix base noQuantum N modulus later) environment
      (0 + (Source.drawEnvelope N +
        (preparationClassicalBudget N + Trial.setupEnvelope N))) := by
  let count := later + 1
  let reserve := allocate base N count
  let source := firstSource base N modulus later
  let prep := prepareBank base noQuantum N modulus count
  let configure := setupBatch base noQuantum N modulus count 0
  have reserveFit : SupportedLedger reserve environment 0 :=
    SupportedLedger.ofBound environment reserve 0
      (fun path => (congrArg ResourcePool.ofList (allocation_trace base N count path)).le)
  have sourceFit : SupportedLedger source environment (Source.drawEnvelope N) :=
    SupportedLedger.ofBound environment source _
      (fun path => Source.draw_pool_le N _ _ _ path)
  have prepFit : SupportedLedger prep environment (preparationClassicalBudget N) :=
    preparation_classical base noQuantum N modulus environment count
  have configureFit : SupportedLedger configure environment (Trial.setupEnvelope N) :=
    SupportedLedger.ofBound environment configure _
      (setupBatch_pool_le base noQuantum N modulus count 0)
  exact SupportedLedger.seq environment reserve (source.seq (prep.seq configure)) reserveFit
    (SupportedLedger.seq environment source (prep.seq configure) sourceFit
      (SupportedLedger.seq environment prep configure prepFit configureFit))

private lemma later_range_classical (wide : 0 < arithmeticBits N) (specification : Input N)
    (later : Nat) :
    let body := fun index : Fin later =>
      nextBatch base noQuantum N modulus specification (later + 1) index.succ
    SupportedLedger (Circuit.forRange later body) environment
      (later • completeBatchClassicalBudget N) := by
  dsimp only
  constructor
  intro Reference History _ incoming result positive
  let body := fun index : Fin later =>
    nextBatch base noQuantum N modulus specification (later + 1) index.succ
  exact Circuit.forRange_supported_projectedPool_le environment keepClassical
    (fun {_} [_] _ => True) later body (completeBatchClassicalBudget N)
    (fun _ {_} [_] _ _ => True.intro)
    (fun index {_} [_] prepared _ observed active =>
      (later_classical base noQuantum N modulus environment wide specification
        (later + 1) index.succ).holds prepared observed active)
    incoming True.intro result positive

private lemma positive_classical (wide : 0 < arithmeticBits N) (specification : Input N)
    (later : Nat) :
    SupportedLedger (positiveCode base noQuantum N modulus specification later) environment
      (runClassicalBudget N (later + 1)) := by
  let count := later + 1
  let opening := firstMemberPrefix base noQuantum N modulus later
  let first := membersAndRecover base noQuantum N modulus specification count 0
  let body := fun index : Fin later =>
    nextBatch base noQuantum N modulus specification count index.succ
  let remaining := Circuit.forRange later body
  let choose := select base noQuantum N count
  let openingBudget := 0 + (Source.drawEnvelope N +
    (preparationClassicalBudget N + Trial.setupEnvelope N))
  let selectionBudget := selectionClassicalBudget N count
  let total := openingBudget + (activeBatchClassicalBudget N +
    (later • completeBatchClassicalBudget N + selectionBudget))
  let assembled := opening.seq (first.seq (remaining.seq choose))
  have chosen : SupportedLedger choose environment selectionBudget :=
    SupportedLedger.ofBound environment choose selectionBudget
      (FirstAccepted.Direct.Optional.Allocation.into_pool_le _ _)
  have future : SupportedLedger remaining environment (later • completeBatchClassicalBudget N) :=
    later_range_classical base noQuantum N modulus environment wide specification later
  have headFit : SupportedLedger opening environment openingBudget :=
    initial_classical base noQuantum N modulus environment later
  have firstPool : SupportedLedger first environment (activeBatchClassicalBudget N) :=
    active_classical base noQuantum N modulus environment wide specification count 0
  have combined : SupportedLedger assembled environment total :=
    SupportedLedger.seq environment opening (first.seq (remaining.seq choose)) headFit
      (SupportedLedger.seq environment first (remaining.seq choose) firstPool
        (SupportedLedger.seq environment remaining choose future chosen))
  have arithmetic : total = runClassicalBudget N (later + 1) :=
    positive_classical_total N later
  have actual : positiveCode base noQuantum N modulus specification later = assembled := rfl
  have bounded : SupportedLedger assembled environment (runClassicalBudget N (later + 1)) :=
    arithmetic ▸ combined
  exact actual.symm ▸ bounded

/-- The real caller input is retained while accounting on its actual positive path. -/
lemma run_supported_classicalLedger_le (wide : 0 < arithmeticBits N) (specification : Input N)
    (count : Nat) {Reference : Register}
    (state : ExecutionState (Store base × Model.HiddenState) (base.register.prod Reference))
    (path : (run base noQuantum N modulus specification count).code.Path)
    (supported : (run base noQuantum N modulus specification count).Supports
      environment Reference state path) :
    classicalLedger ((run base noQuantum N modulus specification count).code.eventTrace path) ≤
      runClassicalBudget N count := by
  classical
  cases count with
  | zero =>
      let selected : (NativeRetryEmpty.code base N).Path := path
      exact (congrArg classicalLedger (NativeRetryEmpty.code_eventTrace base N selected)).le
  | succ later =>
      let code := positiveCode base noQuantum N modulus specification later
      let remember := fun entry : Store base × Model.HiddenState => (entry.1, (entry.2, entry.1))
      let initial := state.mapClassical remember
      change 0 < (((code.execute environment Reference initial).mapClassical
        (fun row => row.2.2.2)).block path).mass at supported
      obtain ⟨result, same, active⟩ :=
        (ExecutionState.mapClassical_block_mass_pos_iff _ _ path).mp supported
      change classicalLedger (code.eventTrace path) ≤ _
      rw [← same]
      exact (positive_classical base noQuantum N modulus environment wide specification
        later).holds initial result active

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
