/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Initialization
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Batch
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Frame.Separation
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Setup
import all QuantumAlg.Algorithms.Factoring.RSA.Measured.Runtime.Source
import all QuantumAlg.Algorithms.Factoring.RSA.Recycling.ClassicalFrame.Layout
import all
  QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.StoreMachine.Recovery.Batch.Program.Runtime
import all QuantumAlg.Core.Execution.Basis.Seeded.Processing
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store
import all QuantumAlg.Core.Execution.Reference.Support

/-!
# The actual borrowed-modulus recovery returns the original batch value

The already drawn stored sample and actual indexed terminal reads supply
the original batch value. Its paid recovery preserves the complete bank
seed and every untouched caller operand, including the actual modulus.
-/

namespace QuantumAlg.Factoring.RSA.Measured.Runtime

noncomputable section

open Execution ClassicalRoutines EkeraHastadStyle.Canonical
open ShortDLP.CompiledMAU.Recycling.Measured

attribute [local instance] Classical.decEq

variable [configuration : Configuration]
  (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
  (input : Input N) (count : Nat) (batch : Fin count)

private abbrev recoveryBank := bankContext base noQuantum N count
private abbrev recoveredFactor := factorRef base N count batch
private abbrev observedParameter :=
  FirstAccepted.cellRead (bankWrite noQuantum N count (parameterRef base N count batch))
private abbrev recoveryModulus := bankInput noQuantum N count (frameModulus N count modulus)

private abbrev recoveryStep :=
  LatticeFixedBatchRecoveryMachine.runtimeStep (model := Model) input
    (recoveryModulus base noQuantum N modulus count)
    (observedParameter base noQuantum N count batch) (terminals base noQuantum N count batch)
    (bankWrite noQuantum N count (recoveredFactor base N count batch))

private lemma recover_execute (environment : Model.Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State (recoveryBank base noQuantum N count) Reference (Model.HiddenState × History)) :
    (recover base noQuantum N modulus input count batch).execute environment Reference state =
      state.mapClassical (fun entry =>
        let next := recoveryStep base noQuantum N modulus input count batch entry.1
        (next.1, (entry.2.1, (entry.2.2, next.2)))) :=
  LatticeFixedBatchRecoveryMachine.runtimeInto_execute (environment := environment) input
    (recoveryModulus base noQuantum N modulus count)
    (observedParameter base noQuantum N count batch) (terminals base noQuantum N count batch)
    (bankWrite noQuantum N count (recoveredFactor base N count batch)) Reference state

private lemma factor_avoids_modulus :
    (bankWrite noQuantum N count (recoveredFactor base N count batch)).key ∉
      (recoveryModulus base noQuantum N modulus count).storageKeys := by
  simp only [bankWrite, recoveryModulus, bankInput, ClassicalWorkspace.Transport.liftWrite_key,
    ClassicalWorkspace.Transport.liftInput_storageKeys]
  intro present
  have missing := Recycling.ClassicalFrame.factor_fresh N (operandContext base N) count batch
  exact missing (frame_modulus_key_mem_operands base N count modulus present)

/-- The next actual batch starts from the same seeded bank and borrowed modulus. -/
lemma recover_ready (environment : Model.Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (recoveryBank base noQuantum N count) Reference (Model.HiddenState × History))
    (seeded : BasisSeeded.Holds (memberSeed base noQuantum N count) state)
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (recoveryModulus base noQuantum N modulus count)).toNat = N) :
    let result := (recover base noQuantum N modulus input count batch).execute
      environment Reference state
    BasisSeeded.Holds (memberSeed base noQuantum N count) result ∧
      ∀ entry, 0 < (result.block entry).mass →
        (entry.1.read (recoveryModulus base noQuantum N modulus count)).toNat = N := by
  let step := recoveryStep base noQuantum N modulus input count batch
  dsimp only
  rw [recover_execute base noQuantum N modulus input count batch environment state]
  refine ⟨BasisSeeded.mapStore (memberSeed base noQuantum N count) state seeded
    (fun store => (step store).1) (fun entry => (entry.2.1, (entry.2.2, (step entry.1).2))), ?_⟩
  intro entry active
  obtain ⟨original, same, sourcePositive⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff _ _ _).mp active
  have returned : (step original.1).1 = entry.1 := congrArg Prod.fst same
  have preservation := (LatticeFixedBatchRecoveryMachine.runtimeInto_callerFrame (model := Model)
    (ctx := recoveryBank base noQuantum N count) input
    (recoveryModulus base noQuantum N modulus count)
    (observedParameter base noQuantum N count batch) (terminals base noQuantum N count batch)
    (bankWrite noQuantum N count (recoveredFactor base N count batch)) original.1)
    (recoveryModulus base noQuantum N modulus count)
    (factor_avoids_modulus base noQuantum N modulus count batch)
  rw [← returned, preservation]
  exact admitted original sourcePositive

private abbrev parentTerminals :
    LatticePairRecoveryBatch.Terminals (callerContext base N count) N
      configuration.additionalMembers :=
  fun index => FirstAccepted.cellRead (packedRef base N count batch index)

/-- The original batch value updates exactly this batch's actual factor destination. -/
def recoveryKernelStore (stored : Store (callerContext base N count)) :
    Store (callerContext base N count) :=
  let sample := Source.chosenSample N (storedSample base N count batch) stored
  stored.write (recoveredFactor base N count batch)
    (LatticeFixedBatchRecoveryMachine.batchValue sample (parentTerminals base N count batch)
      stored)

private lemma batchValue_on_parent (sample : Fin (2 ^ residueSamplingBits N))
    (before : Store (recoveryBank base noQuantum N count)) :
    LatticeFixedBatchRecoveryMachine.batchValue sample (terminals base noQuantum N count batch)
        before =
      LatticeFixedBatchRecoveryMachine.batchValue sample (parentTerminals base N count batch)
        (callerView base noQuantum N count before) := by
  unfold LatticeFixedBatchRecoveryMachine.batchValue
  congr 2
  apply List.Vector.ext
  intro index
  simp only [LatticePairRecoveryBatch.preparedSamples, List.Vector.get_map, List.Vector.get_ofFn]
  congr 1
  funext bit
  unfold BatchMachine.sourceBits
  exact congrArg CShape.Value.toBool
    (parent_input_read base noQuantum N count before
      (.bitsGet (parentTerminals base N count batch index) bit)).symm

/-- Actual recovery writes the original result of the same sampled record and terminal row. -/
lemma recover_parent_kernel (environment : Model.Environment) {Reference : Register}
    {History : Type} [Fintype History]
    (state : State (recoveryBank base noQuantum N count) Reference (Model.HiddenState × History))
    (admitted : ∀ entry, 0 < (state.block entry).mass →
      (entry.1.read (recoveryModulus base noQuantum N modulus count)).toNat = N ∧
        Source.DrawAgreement N input (storedSample base N count batch)
          (sampledParameter base N count batch) (callerView base noQuantum N count entry.1))
    (weight : Store (callerContext base N count) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
        ((recover base noQuantum N modulus input count batch).execute environment Reference state)
        (fun entry _ => weight (callerView base noQuantum N count entry.1)) left right =
      ExecutionState.referenceFiberSum state
        (fun entry _ => weight (recoveryKernelStore base N count batch
          (callerView base noQuantum N count entry.1))) left right := by
  let view := callerView base noQuantum N count
  let transport := parentTransport (callerContext base N count) (caller_noQuantum base noQuantum
    N count) (shortLogBits N) (tradeoffBits N) (arithmeticBits N)
  let destination := recoveredFactor base N count batch
  let update
      (entry : Store (recoveryBank base noQuantum N count) × (Model.HiddenState × History)) :=
    let step := recoveryStep base noQuantum N modulus input count batch entry.1
    (step.1, (entry.2.1, (entry.2.2, step.2)))
  rw [recover_execute base noQuantum N modulus input count batch environment state]
  refine (ExecutionState.referenceFiberSum_mapClassical state update
    (fun entry _ => weight (view entry.1)) left right).trans ?_
  apply ExecutionState.referenceFiberSum_congr_on_positive state _ _
  intro entry active _
  obtain ⟨modulusValue, agreement⟩ := admitted entry active
  let sample := Source.chosenSample N (storedSample base N count batch) (view entry.1)
  let after := (recoveryStep base noQuantum N modulus input count batch entry.1).1
  have parameter : entry.1.read (observedParameter base noQuantum N count batch) =
      parameterValue input sample :=
    (parent_input_read base noQuantum N count entry.1
      (sampledParameter base N count batch)).symm.trans agreement
  have initial : LatticeFixedBatchRecoveryMachine.InitialConditions input sample entry.1
      (observedParameter base noQuantum N count batch) := ⟨parameter⟩
  have actual := LatticeFixedBatchRecoveryMachine.runtimeInto_correct (model := Model)
    (ctx := recoveryBank base noQuantum N count) input sample
    (recoveryModulus base noQuantum N modulus count)
    (observedParameter base noQuantum N count batch) (terminals base noQuantum N count batch)
    (bankWrite noQuantum N count destination) entry.1 modulusValue initial
  apply congrArg weight
  unfold recoveryKernelStore
  apply Store.store_eq_write_of_read_frame (view entry.1) (view after) destination _
  · have readOutput := (parent_input_read base noQuantum N count after
      (FirstAccepted.cellRead destination)).trans
        (congrArg after.read (transport.liftWrite_input destination))
    exact readOutput.trans
      (actual.output.trans (batchValue_on_parent base noQuantum N count batch sample entry.1))
  · intro shape ref different
    have free : (bankWrite noQuantum N count destination).key ∉
        (bankInput noQuantum N count (.storage ref)).storageKeys := by
      simpa only [bankWrite, bankInput, ClassicalWorkspace.Transport.liftWrite_key,
        ClassicalWorkspace.Transport.liftInput_storageKeys, CInputRef.storageKeys,
        List.mem_singleton] using different
    exact (parent_input_read base noQuantum N count after (.storage ref)).trans
      ((actual.callerFrame (bankInput noQuantum N count (.storage ref)) free).trans
        (parent_input_read base noQuantum N count entry.1 (.storage ref)).symm)

end

end QuantumAlg.Factoring.RSA.Measured.Runtime
