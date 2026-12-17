/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Observers
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Initialization

/-!
# The first actual RSA draw on the original caller state

Use the actual retained allocations and source draw, then eliminate the
physical preparation and paid setup from original caller observations.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured
open ShortDLP.CompiledMAU.Recycling.Measured.Runtime

attribute [local instance] Classical.decEq

private lemma register_transport_referenceFiberSum {Label : Type} [Fintype Label]
    {R S Reference : Register} (same : R = S)
    (state : ExecutionState Label (R.prod Reference)) (weight : Label → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        (Eq.mp (congrArg (fun register : Register => ExecutionState Label
          (register.prod Reference)) same) state)
        (fun entry _ => weight entry) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => weight entry) left right := by
  cases same
  rfl

variable {batchExtra : Nat} [configuration : Configuration batchExtra]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))

/-- Original retained values, including the complete original batch frame. -/
def allocatedStore (count : Nat) (store : Store base) : Store (callerContext base N count) :=
  Recycling.ClassicalFrame.pushStore (operandContext base N) N count
    (RetainedCells.pushStore base (operandShapes N) store)

private lemma allocated_referenceFiberSum (count : Nat) (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (weight : Store (callerContext base N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum ((allocate base N count).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (allocatedStore base N count entry.1)) left right := by
  let shapes := operandShapes N
  let cells := RetainedCells.allocate (model := Model) base shapes
  let frame := Recycling.ClassicalFrame.allocate (operandContext base N) N count
  refine (Circuit.referenceFiberSum_execute_seq cells frame environment state weight
    left right).trans ?_
  refine (Recycling.ClassicalFrame.rsaRecyclingFrame_allocate_referenceFiberSum
    (environment := environment) (operandContext base N) N count
    (cells.execute environment Reference state) weight left right).trans ?_
  rw [RetainedCells.allocate_execute, register_transport_referenceFiberSum,
    ExecutionState.referenceFiberSum_mapClassical] <;> rfl

/-- Paid setup preserves every original parent-store observation and both reference coordinates. -/
lemma setupBatch_referenceFiberSum (count : Nat) (batch : Fin count)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State (bankContext base noQuantum N count) Reference (Model.HiddenState × History))
    (weight : Store (callerContext base N count) → ℂ)
    (observer : OriginalObserver base N count weight) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((setupBatch base noQuantum N modulus count batch).execute environment Reference state)
        (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right := by
  let source := liveModulus base noQuantum N count modulus
  let parameter := liveParameter base noQuantum N count batch
  let cells := bankCells base noQuantum N count
  let update (entry : Store (bankContext base noQuantum N count) × (Model.HiddenState × History)) :=
    let step := Trial.setupStep source parameter cells entry.1
    (step.1, (entry.2.1, (entry.2.2, step.2)))
  change ExecutionState.referenceFiberSum
    ((Trial.setup source parameter cells).execute environment Reference state) _ _ _ = _
  rw [Trial.setup_execute source parameter cells environment Reference state]
  refine (ExecutionState.referenceFiberSum_mapClassical state update
    (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right).trans ?_
  apply congrArg (fun take => ExecutionState.referenceFiberSum state take left right)
  funext entry _
  exact observer _ _ (setup_original_reads base N count noQuantum modulus batch entry.1)

/-- The executed first prefix carries precisely the original source draw on the allocated Store. -/
lemma firstMemberPrefix_reference_kernel (input : Input N) (laterCount : Nat)
    (environment : Model.Environment) {Reference : Register} {History : Type} [Fintype History]
    (state : State base Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass → (entry.1.read modulus).toNat = N)
    (weight : Store (callerContext base N (laterCount + 1)) → ℂ)
    (observer : OriginalObserver base N (laterCount + 1) weight) (left right : Reference.Index) :
    let count := laterCount + 1
    ExecutionState.referenceFiberSum
      ((firstMemberPrefix base noQuantum N modulus laterCount).execute environment Reference state)
      (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => Source.sourceKernel N (parameterRef base N count 0) input
          (sampleRef base N count 0) weight (allocatedStore base N count entry.1)) left right := by
  dsimp only
  let count := laterCount + 1
  let retain := allocate base N count
  let draw := firstSource base N modulus laterCount
  let prepare := prepareBank base noQuantum N modulus count
  let setup := setupBatch base noQuantum N modulus count 0
  let retained := retain.execute environment Reference state
  let drawn := draw.execute environment Reference retained
  let prepared := prepare.execute environment Reference drawn
  let view := callerView base noQuantum N count
  let bankWeight := fun store => weight (view store)
  have setupLaw := setupBatch_referenceFiberSum base noQuantum N modulus count 0
    environment prepared weight observer left right
  have prepareLaw := Preparation.runtimePrepare_reference_store (callerContext base N count)
    (caller_noQuantum base noQuantum N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
    (frameModulus N count modulus) environment Reference drawn bankWeight left right
  have original :
      ExecutionState.referenceFiberSum prepared (fun entry _ => bankWeight entry.1)
          left right =
        ExecutionState.referenceFiberSum drawn (fun entry _ => weight entry.1) left right := by
    refine prepareLaw.trans ?_
    apply congrArg (fun take => ExecutionState.referenceFiberSum drawn take left right)
    funext entry _
    exact congrArg weight (PreparationObservation.preparedStore_parentStore
      (callerContext base N count) (caller_noQuantum base noQuantum N count) (shortLogBits N)
      (tradeoffBits N) (arithmeticBits N) entry.1)
  have drawLaw := Source.draw_reference_kernel N (frameModulus N count modulus)
    (parameterRef base N count 0) input (sampleRef base N count 0)
    (frame_source_writable base N count modulus 0).1 environment retained
    (allocated_modulus_supported base N modulus count environment state admitted)
    weight left right
  refine (Circuit.referenceFiberSum_execute_seq retain (draw.seq (prepare.seq setup))
    environment state bankWeight left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq draw (prepare.seq setup) environment
    retained bankWeight left right).trans ?_
  refine (Circuit.referenceFiberSum_execute_seq prepare setup environment drawn
    bankWeight left right).trans ?_
  exact setupLaw.trans (original.trans (drawLaw.trans (allocated_referenceFiberSum base N count
    environment state (Source.sourceKernel N (parameterRef base N count 0) input
      (sampleRef base N count 0) weight) left right)))

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
