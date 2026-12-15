/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
import all
  QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Preparation.Execution

/-! # Native trial packing on complete caller/reference observations -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial

noncomputable section

open Execution
open ShortDLP.CompiledMAU.Recycling.Measured

variable (caller : RuntimeCtx .quantum) (noQuantum : caller.quantumWires = [])
  (m ell width : Nat)
  (generator target : CInputRef caller (.unsignedWord width))
  (modulus : CInputRef caller (.unsignedWord (width + 1)))
  (result : CWriteRef caller (.bits (resultBits m ell)))

/-- The complete parent Store after the real packing update. -/
def packedParentObservation (store : Store (Bank caller noQuantum m ell width)) : Store caller :=
  (parentStore caller noQuantum m ell width store).write result
    (Packing.packedReadoutValue m ell ((resultRead caller noQuantum m ell width).eval store))

/-- On the actual ordered readout writes the observer uses the original source terminal. -/
lemma packed_parent_observation_tags (original : Store caller) (readout : MemberReadouts m ell) :
    packedParentObservation caller noQuantum m ell width result
        (memberReadoutStore caller noQuantum m ell width
          (PreparationObservation.preparedStore caller noQuantum m ell width original) readout) =
      original.write result (.bits (measuredMemberTerminalEquiv m ell width readout)) := by
  unfold packedParentObservation
  rw [memberReadoutStore_parentStore, PreparationObservation.preparedStore_parentStore,
    memberReadoutStore_resultRead,
    measuredPackedReadout_terminal caller noQuantum m ell width
      (PreparationObservation.preparedStore caller noQuantum m ell width original) readout]
  rfl

/-- The trial's paid terminal write composes with every prepared-member reference observation. -/
lemma program_parent_reference_after_member (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State caller Reference (model.HiddenState × History))
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((program caller noQuantum m ell width generator target modulus result).execute
        environment Reference state)
      (fun entry _ => weight (parentStore caller noQuantum m ell width entry.1)) left right =
    ExecutionState.referenceFiberSum
      ((prepared caller noQuantum m ell width generator target modulus).execute
        environment Reference state)
      (fun entry _ => weight (packedParentObservation caller noQuantum m ell width result entry.1))
      left right := by
  rw [program, Circuit.execute_seq]
  simp only [State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  exact Packing.measuredPacking_parent_referenceFiberSum caller noQuantum m ell width
    result environment ((prepared caller noQuantum m ell width generator target modulus).execute
      environment Reference state) weight left right

/-- Real parallel reset and the paid runtime loader preserve each full Store/reference fiber. -/
lemma restart_reference_store (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Bank caller noQuantum m ell width) Reference (model.HiddenState × History))
    (weight : Store (Bank caller noQuantum m ell width) → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((restart caller noQuantum m ell width modulus).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
      ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) left right := by
  rw [restart, Circuit.execute_seq]
  simp only [State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  exact (Preparation.seedProgram_reference_store width
    (context_wires caller noQuantum m ell width) (Stream.input caller noQuantum m ell width modulus)
    environment Reference ((BankReset.code caller noQuantum m ell width).execute environment
      Reference state) weight left right).trans
    (BankReset.measuredBankReset_referenceFiberSum (environment := environment)
      caller noQuantum m ell width state weight left right)

/-- Every packed observation survives the actual retry restart. -/
lemma round_parent_reference_after_sampled (environment : model.Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State (Bank caller noQuantum m ell width) Reference (model.HiddenState × History))
    (weight : Store caller → ℂ) (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((round caller noQuantum m ell width generator target modulus result).execute
        environment Reference state)
      (fun entry _ => weight (parentStore caller noQuantum m ell width entry.1)) left right =
    ExecutionState.referenceFiberSum
      ((sampled caller noQuantum m ell width generator target modulus result).execute
        environment Reference state)
      (fun entry _ => weight (parentStore caller noQuantum m ell width entry.1)) left right := by
  rw [round, Circuit.execute_seq]
  simp only [State.mapHistory, ExecutionState.referenceFiberSum_mapClassical]
  exact restart_reference_store caller noQuantum m ell width modulus environment Reference _
    (fun store => weight (parentStore caller noQuantum m ell width store)) left right

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Runtime.Member.Trial
