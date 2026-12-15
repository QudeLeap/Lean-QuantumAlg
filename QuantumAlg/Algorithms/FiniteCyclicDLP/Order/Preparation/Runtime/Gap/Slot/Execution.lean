/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Record
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Selector.Values
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Slot.Record
import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord.Classical
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # One actual paid slot including classical selectors, path, and quantum action -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private abbrev NativeModel (width : Nat) (oracles : OracleModel) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 (width + 1)) oracles BitWord.model

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    (scratch : SlotScratch ctx width)
    (order zero one : CInputRef ctx (.unsignedWord (width + 1)))
    (suffix : Fin (width + 1) → CWriteRef ctx (.unsignedWord (width + 1)))
    (oneBit : CInputRef ctx (.unsignedWord 1))
    (position : Fin (width + 1) ↪ Fin ctx.systemCount)
    (qubit : ∀ index, (ctx.quantumLayout.wire (position index)).dimension = 2)
    (lower upper : Fin (width + 1)) (before : lower < upper)
    (physical : OpenRotationPlacement (position lower) (position upper)
      oneBit (readWord (suffix lower)))

/-- The same slot used by the paid schedule retains its complete native path. -/
def paidSlotRecord (store : Store ctx) (allowAllocation : Bool := true) :
    Store ctx × (paidSlot (oracles := oracles) scratch order zero one suffix oneBit position qubit
      lower upper before physical allowAllocation).Path :=
  let active := gapChoice scratch.gap
  let first := firstChoice scratch
  let full := rotation (oracles := oracles) (operations := BitWord.model)
    (services := ClassicalOracleModel.empty) (allowAllocation := false) oneBit
    (readWord (suffix lower)) 0 (position upper) (qubit upper)
  let opened := placedOpenRotation (oracles := oracles) physical
  let tail := gapHadamards (oracles := oracles) position qubit lower upper before
  let app := rotationApplication oneBit (readWord (suffix lower)) 0 (position upper) (qubit upper)
  Circuit.sequenceStoreRecord
    (slotSelector (model := NativeModel width oracles) scratch order zero one suffix oneBit
      lower upper before allowAllocation)
    (Circuit.embed (allowAllocation := allowAllocation) (ContextEmbedding.identity ctx)
      (gapCode active first full opened tail))
    (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one suffix oneBit
      lower upper before (allowAllocation := allowAllocation))
    (gapCodeRecord active first full opened tail
      (fun current => (current, GateModel.Operands.readWords app current))
      (placedOpenRotationRecord physical)) store

/-- Only the paid selector writes classical scratch during the entire slot. -/
lemma paidSlotRecord_store (store : Store ctx) (allowAllocation : Bool := true) :
    (paidSlotRecord (oracles := oracles) scratch order zero one suffix oneBit position qubit
      lower upper before physical store allowAllocation).1 =
        (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one suffix
          oneBit lower upper before store allowAllocation).1 := by
  unfold paidSlotRecord
  rw [Circuit.sequenceStoreRecord_store]
  exact gapCodeRecord_store _ _ _ _ _ _ _ (fun _ => rfl) (fun _ => rfl) _

/-- Every later active or idle slot keeps the original order, constants, and all paid words. -/
lemma paidSlot_slotValues (N : Nat) (store : Store ctx)
    (values : SlotValues order zero one suffix oneBit N store)
    (orderFree : scratch.FreshFor order) (zeroFree : scratch.FreshFor zero)
    (oneFree : scratch.FreshFor one) (oneBitFree : scratch.FreshFor oneBit)
    (suffixFree : ∀ index, scratch.FreshFor (readWord (suffix index)))
    (allowAllocation : Bool := true) :
    SlotValues order zero one suffix oneBit N
      (paidSlotRecord (oracles := oracles) scratch order zero one suffix oneBit position qubit
        lower upper before physical store allowAllocation).1 := by
  rw [paidSlotRecord_store (allowAllocation := allowAllocation), slotSelector_sameStore]
  exact slotSelector_slotValues (model := NativeModel width oracles) order zero one suffix oneBit
    scratch lower upper before N store values orderFree zeroFree oneFree oneBitFree suffixFree

/-- The actual paid bits select the remaining action after the real Store writes. -/
def paidSlotOperator (environment : oracles.Interpretation) (store : Store ctx)
    (allowAllocation : Bool := true) :
    UnitaryOperator ctx.register :=
  let next := (slotSelectorRecord (model := NativeModel width oracles) scratch order zero one
    suffix oneBit lower upper before store allowAllocation).1
  let tail := gapHadamards (oracles := oracles) position qubit lower upper before
  let app := rotationApplication oneBit (readWord (suffix lower)) 0 (position upper) (qubit upper)
  if (next.read (gapChoice scratch.gap)).toBool then
    tail.matrix environment *
      (if (next.read (firstChoice scratch)).toBool then app.localOperator next
        else placedOpenRotationOperator physical environment next)
  else 1

/-- The actual paid selector and fixed conditional preserve arbitrary caller coherence. -/
lemma paidSlot_executeStoreUnitaryRecord (environment : (NativeModel width oracles).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (ClassicalOracleModel.empty.HiddenState × History))
    (allowAllocation : Bool := true) :
    Circuit.ExecutesStoreUnitaryRecord
      (paidSlot scratch order zero one suffix oneBit position qubit lower upper before physical
        allowAllocation)
      (paidSlotRecord scratch order zero one suffix oneBit position qubit lower upper before
        physical (allowAllocation := allowAllocation))
      (paidSlotOperator scratch order zero one suffix oneBit position qubit lower upper before
        physical environment.quantum (allowAllocation := allowAllocation))
      environment Reference state := by
  let selector := slotSelector (model := NativeModel width oracles) scratch order zero one
    suffix oneBit lower upper before allowAllocation
  let selected := slotSelectorRecord (model := NativeModel width oracles) scratch order zero
    one suffix oneBit lower upper before (allowAllocation := allowAllocation)
  let active := gapChoice scratch.gap
  let first := firstChoice scratch
  let fullCode := rotation (oracles := oracles) (operations := BitWord.model)
    (services := ClassicalOracleModel.empty) (allowAllocation := false) oneBit
    (readWord (suffix lower)) 0 (position upper) (qubit upper)
  let openCode := placedOpenRotation (oracles := oracles) physical
  let hadamards := gapHadamards (oracles := oracles) position qubit lower upper before
  let app := rotationApplication oneBit (readWord (suffix lower)) 0 (position upper) (qubit upper)
  let fullRecord := fun input : Store ctx => (input, GateModel.Operands.readWords app input)
  let placedRecord := placedOpenRotationRecord (oracles := oracles) physical
  let selectedCode := gapCode active first fullCode openCode hadamards
  let placed := Circuit.embed (allowAllocation := allowAllocation)
    (ContextEmbedding.identity ctx) selectedCode
  let branchRecord := gapCodeRecord active first fullCode openCode hadamards
    fullRecord placedRecord
  let branchOperator (store : Store ctx) :=
    if (store.read active).toBool then hadamards.matrix environment.quantum *
      (if (store.read first).toBool then app.localOperator store
        else placedOpenRotationOperator physical environment.quantum store)
    else 1
  have runSelector (Ref : Register) {H : Type} [Fintype H]
      (input : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord selector
        selected (fun _ => 1)
        environment Ref input :=
    Circuit.HasStoreUnitaryRecordOn.of_classical (fun _ => True) selector
      selected environment
      (fun ref {_} _ current => slotSelector_execute scratch order zero one suffix oneBit lower
        upper before environment ref current allowAllocation)
      Ref input (fun _ _ => trivial)
  have runBranch (Ref : Register) {H : Type} [Fintype H]
      (input : State ctx Ref (ClassicalOracleModel.empty.HiddenState × H)) :
      Circuit.ExecutesStoreUnitaryRecord placed branchRecord branchOperator environment Ref input :=
    (Circuit.execute_identity_embed selectedCode environment Ref input).trans
      (gapCode_executeStoreUnitaryRecord active first fullCode openCode hadamards
        fullRecord placedRecord app.localOperator
        (placedOpenRotationOperator physical environment.quantum) environment
        (rotation_executeStoreUnitaryRecord oneBit (readWord (suffix lower)) 0
          (position upper) (qubit upper) environment)
        (placedOpenRotation_executeStoreUnitaryRecord physical environment) Ref input)
  have actual := Circuit.execute_sequenceStoreUnitaryRecord selector placed
    selected branchRecord (fun _ => 1) branchOperator environment
    (by intro ref prior finite input; exact runSelector ref input)
    (by intro ref prior finite input; exact runBranch ref input) Reference state
  unfold Circuit.ExecutesStoreUnitaryRecord paidSlotRecord paidSlotOperator
  simp only [mul_one] at actual
  refine actual.trans ?_
  exact @ExecutionState.executionState_mapClassical_congr _ _ _ _ _ _ _ _ _ _ rfl

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
