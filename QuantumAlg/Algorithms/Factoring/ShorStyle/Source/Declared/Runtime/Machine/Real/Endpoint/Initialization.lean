/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Endpoint.Placement
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Machine.Real.Loop.Domain
import all QuantumAlg.Algorithms.Factoring.ShorStyle.Source.Declared.Runtime.Initialized.Observation
import all QuantumAlg.Core.Execution.Reference.Admission

/-!
# The actual persistent initialization supplies the runtime admission

The same caller modulus is kept through the five retained allocations,
the paid latch clear and genuine owned zero preparation. The initial
persistent first-success option is empty.
-/

namespace QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine

open Execution ClassicalRoutines
open CapacityLoop CapacityRound

noncomputable section

local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])

private lemma allocation_read_reference (n : Nat) {shape : CShape}
    (input : CInputRef base shape) (environment : (executionModel n).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((executionModel n).HiddenState × History))
    (weight : shape.Value → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((Persistent.allocation (model := executionModel n) base n).execute
        environment Reference state)
      (fun entry _ => weight (entry.1.read (liftStorageInput base n input))) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => weight (entry.1.read input))
        left right := by
  let first := Circuit.retain (model := executionModel n) base base.canonicalFreshKey
    (.option (.unsignedWord (modulusBits n))) base.canonicalFreshKey_fresh
  let second := Circuit.retain (model := executionModel n) (Persistent.resultContext base n)
    (Persistent.resultContext base n).canonicalFreshKey
    (.product .bit (.unsignedWord (modulusBits n)))
    (Persistent.resultContext base n).canonicalFreshKey_fresh
  let third := Circuit.retain (model := executionModel n) (Persistent.candidateContext base n)
    (Persistent.candidateContext base n).canonicalFreshKey .bit
    (Persistent.candidateContext base n).canonicalFreshKey_fresh
  let fourth := Circuit.retain (model := executionModel n) (Persistent.acceptedContext base n)
    (Persistent.acceptedContext base n).canonicalFreshKey (.unsignedWord (modulusBits n))
    (Persistent.acceptedContext base n).canonicalFreshKey_fresh
  let fifth := Circuit.retain (model := executionModel n) (Persistent.selectedContext base n)
    (Persistent.selectedContext base n).canonicalFreshKey .bit
    (Persistent.selectedContext base n).canonicalFreshKey_fresh
  let atFirst := input.underRetained base.canonicalFreshKey
    (.option (.unsignedWord (modulusBits n))) base.canonicalFreshKey_fresh
  let atSecond := atFirst.underRetained (Persistent.resultContext base n).canonicalFreshKey
    (.product .bit (.unsignedWord (modulusBits n)))
    (Persistent.resultContext base n).canonicalFreshKey_fresh
  let atThird := atSecond.underRetained (Persistent.candidateContext base n).canonicalFreshKey
    .bit (Persistent.candidateContext base n).canonicalFreshKey_fresh
  let atFourth := atThird.underRetained (Persistent.acceptedContext base n).canonicalFreshKey
    (.unsignedWord (modulusBits n)) (Persistent.acceptedContext base n).canonicalFreshKey_fresh
  let afterFirst := first.execute environment Reference state
  let afterSecond := second.execute environment Reference afterFirst
  let afterThird := third.execute environment Reference afterSecond
  let afterFourth := fourth.execute environment Reference afterThird
  let observe (store : Store (Persistent.context base n)) :=
    weight (store.read (liftStorageInput base n input))
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) first
    (second.seq (third.seq (fourth.seq fifth))) state observe left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) second
    (third.seq (fourth.seq fifth)) afterFirst observe left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) third
    (fourth.seq fifth) afterSecond observe left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) fourth fifth
    afterThird observe left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_retain_input atFourth _ _ _ environment
    afterFourth weight left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_retain_input atThird _ _ _ environment
    afterThird weight left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_retain_input atSecond _ _ _ environment
    afterSecond weight left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_retain_input atFirst _ _ _ environment
    afterFirst weight left right).trans ?_
  exact Circuit.referenceFiberSum_execute_retain_input input _ _ _ environment
    state weight left right

private lemma ready_read_reference (n : Nat) {shape : CShape}
    (input : CInputRef base shape) (environment : (executionModel n).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((executionModel n).HiddenState × History))
    (weight : shape.Value → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((Initialized.ready base noQuantum n).execute environment Reference state)
      (fun entry _ => weight (entry.1.read (liftBankInput base noQuantum n input))) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => weight (entry.1.read input))
        left right := by
  let kept := liftStorageInput base n input
  let initializeBank := Persistent.initialization (model := executionModel n) base n
  let prepare := Sampling.prepare (Persistent.context base n)
    (Initialized.noQuantumStorage base noQuantum n) n
  let initial := initializeBank.execute environment Reference state
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) initializeBank
    prepare state (fun store => weight (store.read (liftBankInput base noQuantum n input)))
    left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_prepareZero_input (environment := environment)
    kept (Persistent.context base n).canonicalFreshKey (layout n)
    (Persistent.context base n).canonicalFreshKey_fresh
    (allocationDisjoint (Persistent.context base n)
      (Initialized.noQuantumStorage base noQuantum n) n) initial weight left right).trans ?_
  let allocated := Persistent.allocation (model := executionModel n) base n
  let updated := allocated.execute environment Reference state
  let op := NativeFactorScan.clearAcceptedOp (Persistent.cells base n)
  refine (Circuit.referenceFiberSum_execute_seq (environment := environment) allocated
    (BitWord.instruction (execution := executionModel n) op) state
    (fun store => weight (store.read kept)) left right).trans ?_
  have frame : op.outputRef.key ∉ kept.storageKeys := by
    rw [persistent_read_keys]
    exact retained_destination_free base n input _
      (List.get_mem (Persistent.retainedKeys base n) (2 : Fin 5))
  rw [BitWord.bitWord_instruction_execute, ExecutionState.referenceFiberSum_mapClassical]
  refine Eq.trans ?_ (allocation_read_reference base n input environment state weight left right)
  apply congrArg (fun value => ExecutionState.referenceFiberSum updated value left right)
  funext recorded basis
  exact congrArg weight
    (Store.read_applyOp_of_not_mem_storageKeys recorded.1 op kept frame)

private lemma readyAt_admitted {N : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (n width : Nat) (same : modulusBits n = width)
    (modulus : CInputRef base (.unsignedWord (width + 1)))
    (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    Admitted declared (liftBankInput base noQuantum n modulus)
      (refsAt base noQuantum n width same)
      ((readyAt base noQuantum n width same).execute environment Reference state) := by
  subst width
  let prepared := (Initialized.ready base noQuantum n).execute environment Reference state
  let read := liftBankInput base noQuantum n modulus
  constructor
  · apply ExecutionState.supported_of_reference_zero prepared
      (fun entry => (entry.1.read read).toNat = N)
    intro left right
    exact (ready_read_reference base noQuantum n modulus environment state
      (fun value => if value.toNat = N then 0 else 1) left right).trans
      (ExecutionState.referenceFiberSum_bad_eq_zero state _ legal left right)
  · intro entry positive
    have empty := ExecutionState.supported_of_reference_zero prepared
      (fun item => NativeFactorScan.latchValue (Initialized.cells base noQuantum n)
        item.1 = .optionNone) (by
      intro left right
      refine (Initialized.ready_latch_reference base noQuantum n (environment := environment)
        state (fun value => if value = .optionNone then 0 else 1) left right).trans ?_
      simp [ExecutionState.referenceFiberSum])
      entry positive
    change SoundOrEmpty declared
      (NativeFactorScan.latchValue (Initialized.cells base noQuantum n) entry.1)
    rw [empty]
    intro word impossible
    cases impossible
  · exact Initialized.ready_seeded base noQuantum n (environment := environment) state

/-- The original physical initializer proves the actual runtime loop's entry condition. -/
lemma ready_admitted {N width : Nat} (declared : NumberTheory.Factoring.SemiprimeFactorModel N)
    (modulus : CInputRef base (.unsignedWord (width + 1)))
    (environment : (CapacityQuery.model width).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference ((CapacityQuery.model width).HiddenState × History))
    (legal : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N) :
    Admitted declared (liftInput base noQuantum width modulus) (refs base noQuantum width)
      ((ready base noQuantum width).execute environment Reference state) :=
  readyAt_admitted base noQuantum declared (geometry width) width
    (CapacityZero.geometry_width width) modulus environment state legal

end

end QuantumAlg.Factoring.ShorStyle.Canonical.DeclaredSource.Runtime.CapacityMachine
