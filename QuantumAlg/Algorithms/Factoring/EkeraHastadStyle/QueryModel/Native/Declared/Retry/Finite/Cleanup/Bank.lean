/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Reference
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Slots.Caller
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Reference

/-!
# Physical reset and selector framing for the EH retry bank

These proofs concern the fixed terminal reset and stored selector cells.
They are shared by the actual finite executions on the original bank.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
namespace Cleanup

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)
variable {environment : (model N).Environment}

/-- The final real reset acts on all and only the original declared bank. -/
def reset : Circuit (model N) (Retry.context base noQuantum N)
    (Retry.context base noQuantum N) :=
  Declared.resetBank (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N

/-- Terminal cleanup establishes physical zero in every complete store-reference block. -/
lemma reset_seeded {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference
      ((model N).HiddenState × History)) :
    BasisSeeded.Holds (Retry.context base noQuantum N).quantumLayout.zeroLabel
      ((reset base noQuantum N).execute environment Reference state) :=
  Declared.reset_seeded (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N state

/-- Cleanup preserves each actual store-weighted reference matrix, including off-diagonal terms. -/
lemma reset_reference {Reference : Register} {History : Type} [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (weight : Store (Retry.context base noQuantum N) → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((reset base noQuantum N).execute environment Reference state)
      (fun entry _ => weight entry.1) left right =
    ExecutionState.referenceFiberSum state (fun entry _ => weight entry.1) left right :=
  Declared.reset_reference (Batch.storageContext (Retry.callerContext base N) N)
    (Batch.storage_empty (Retry.callerContext base N) (Retry.caller_empty base noQuantum N) N)
    N state weight left right

/-- The extra paid pack leaves the persistent selector cells unchanged in
every weighted reference matrix entry. -/
lemma pack_selected_reference {Reference : Register} {History : Type}
    [Fintype History]
    (state : State (Retry.context base noQuantum N) Reference
      ((model N).HiddenState × History))
    (weight : (LatticeBatchRecoveryOutput.OutputShape N).Value → ℂ)
    (left right : Reference.Index) :
    ExecutionState.referenceFiberSum
      ((Retry.pack base noQuantum N).execute environment Reference state)
      (fun entry _ => weight (Optional.selectedValue
        (Retry.selectionRefs base noQuantum N).selection entry.1)) left right =
    ExecutionState.referenceFiberSum state
      (fun entry _ => weight (Optional.selectedValue
        (Retry.selectionRefs base noQuantum N).selection entry.1)) left right := by
  let update := fun entry : Store (Retry.context base noQuantum N) ×
      ((model N).HiddenState × History) =>
    ((Retry.packStep base noQuantum N entry.1).1,
      (entry.2.1, (entry.2.2, (Retry.packStep base noQuantum N entry.1).2)))
  let observe := fun store : Store (Retry.context base noQuantum N) =>
    weight (Optional.selectedValue (Retry.selectionRefs base noQuantum N).selection store)
  have executed := congrArg
    (fun output : State (Retry.context base noQuantum N) Reference
        ((model N).HiddenState × (History × (Retry.pack base noQuantum N).Path)) =>
      ExecutionState.referenceFiberSum output (fun entry _ => observe entry.1) left right)
    (Retry.pack_execute (environment := environment) base noQuantum N Reference state)
  refine executed.trans ((ExecutionState.referenceFiberSum_mapClassical state update
    (fun entry _ => observe entry.1) left right).trans ?_)
  apply congrArg
    (fun observed : (Store (Retry.context base noQuantum N) ×
        ((model N).HiddenState × History)) →
          (Retry.context base noQuantum N).register.Index → ℂ =>
      ExecutionState.referenceFiberSum state observed left right)
  funext entry basis
  have separate : (Retry.factorRef base noQuantum N).key ∉
      (Retry.selectionInput base noQuantum N).storageKeys := by
    rw [← Retry.caller_selectionInput base noQuantum N]
    exact Batch.caller_factor_separated (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (Retry.originalSelectionInput base N)
  have frame := Retry.pack_frame base noQuantum N entry.1
    (Retry.selectionInput base noQuantum N) separate
  simpa only [observe, Retry.selectedValue_selectionInput] using
    congrArg (fun selected => weight (CShape.packOption selected)) frame

end

end Cleanup
end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.Retry.Finite
