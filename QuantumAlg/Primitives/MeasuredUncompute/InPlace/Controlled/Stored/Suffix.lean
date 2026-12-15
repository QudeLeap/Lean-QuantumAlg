/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Circuit.UnitaryRecord
import all QuantumAlg.Core.Execution.Classical.Composition.Unitary
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Native
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Runtime
import all QuantumAlg.Primitives.MeasuredUncompute.InPlace.Controlled.Stored.Phase
import all QuantumAlg.Primitives.MeasuredUncompute.ReusedProduct.Controlled

/-! # The fixed stored suffix of controlled measured arithmetic -/

namespace QuantumAlg.MeasuredUncompute.InPlaceControlled.StoredSuffix

noncomputable section

open Execution EncodedBit GateSpec MAU.Inversion.SharedEEA

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value

private abbrev Model := ExecutionModel.quantum AlgorithmGate.model .empty
private abbrev Code (width : Nat) (allowAllocation : Bool) :=
  Circuit Model (context width) (context width) allowAllocation

private def productWord (modulus : Nat) (reverse : Bool) : NativeCircuit modulus.size :=
  let gates := ReusedProduct.Controlled.computeGates modulus.size
    (InPlaceArithmetic.modulusWord modulus)
  programList (nativeLayout modulus.size) .empty (if reverse then gates.reverse else gates)

private def activePhase (width : Nat) (allowAllocation : Bool) : Code width allowAllocation :=
  StoredPhase.code width (ReusedProduct.Controlled.word width)
    (ReusedProduct.Controlled.different width) allowAllocation

private def inactivePhase (width : Nat) (allowAllocation : Bool) : Code width allowAllocation :=
  StoredPhase.zeroCode width (liftedInactiveWord width) (inactive_separated width) allowAllocation

/-- Real recomputation and uncomputation surround the original two fixed phase controls. -/
def correctionCode (modulus : Nat) (allowAllocation : Bool) :
    Code modulus.size allowAllocation :=
  let width := modulus.size
  let compute := nativeCode width (productWord modulus false) allowAllocation
  let uncompute := nativeCode width (productWord modulus true) allowAllocation
  (compute.seq ((activePhase width allowAllocation).seq uncompute)).seq
    (inactivePhase width allowAllocation)

/-- Emit the original forward or backward word, fixed correction, and actual swap. -/
def code (operation : InPlaceTarget.Operation) (modulus : Nat) (prime : Nat.Prime modulus)
    (allowAllocation : Bool := true) : Code modulus.size allowAllocation :=
  let width := modulus.size
  let finish := nativeCode width (swap width) allowAllocation
  let back := nativeCode width (backward modulus prime) allowAllocation
  let correct := correctionCode modulus allowAllocation
  match operation with
  | .division => back.seq (correct.seq finish)
  | .multiplication =>
      (nativeCode width (reusedForward modulus prime) allowAllocation).seq
        (correct.seq (back.seq finish))

private def activeRecord (width : Nat) (allowAllocation : Bool) (store : Store (context width)) :
    (activePhase width allowAllocation).Path :=
  StoredPhase.record width (ReusedProduct.Controlled.word width)
    (ReusedProduct.Controlled.different width) store allowAllocation

private def inactiveRecord (width : Nat) (allowAllocation : Bool) (store : Store (context width)) :
    (inactivePhase width allowAllocation).Path :=
  StoredPhase.zeroRecord width (liftedInactiveWord width) (inactive_separated width)
    store allowAllocation

def correctionRecord (modulus : Nat) (allowAllocation : Bool)
    (store : Store (context modulus.size)) : (correctionCode modulus allowAllocation).Path :=
  (((), (activeRecord modulus.size allowAllocation store, ())),
    inactiveRecord modulus.size allowAllocation store)

/-- Retain both copies of every real measurement read without modifying the original result. -/
def record (operation : InPlaceTarget.Operation) (modulus : Nat) (prime : Nat.Prime modulus)
    (allowAllocation : Bool) (store : Store (context modulus.size)) :
    (code operation modulus prime allowAllocation).Path :=
  match operation with
  | .division => ((), (correctionRecord modulus allowAllocation store, ()))
  | .multiplication => ((), (correctionRecord modulus allowAllocation store, ((), ())))

private abbrev Realizes {width : Nat} {allowAllocation : Bool}
    (body : Code width allowAllocation) (path : Store (context width) → body.Path)
    (word : Store (context width) → NativeCircuit width) (environment : Model.Environment) :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State (context width) Reference (Model.HiddenState × History)),
    Circuit.ExecutesStoreUnitaryRecord body (fun store => (store, path store))
      (fun store => (runtimeProgram width (word store)).matrix environment.quantum)
      environment Reference state

private lemma realizes_native {width : Nat} (word : NativeCircuit width)
    (allowAllocation : Bool) (environment : Model.Environment) :
    Realizes (nativeCode width word allowAllocation) (fun _ => ()) (fun _ => word)
      environment := by
  intro Reference History _ state
  unfold Circuit.ExecutesStoreUnitaryRecord
  exact (Circuit.execute_unitary environment state (runtimeProgram width word)).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma realizes_seq {width : Nat} {allowAllocation : Bool}
    {first second : Code width allowAllocation} {pathFirst : Store (context width) → first.Path}
    {pathSecond : Store (context width) → second.Path}
    {wordFirst wordSecond : Store (context width) → NativeCircuit width}
    {environment : Model.Environment}
    (head : Realizes first pathFirst wordFirst environment)
    (tail : Realizes second pathSecond wordSecond environment) :
    Realizes (first.seq second) (fun store => (pathFirst store, pathSecond store))
      (fun store => (wordFirst store).seq (wordSecond store)) environment := by
  intro Reference History _ state
  unfold Realizes at head tail
  unfold Circuit.ExecutesStoreUnitaryRecord at head tail ⊢
  have actual := Circuit.execute_sequenceStoreUnitaryRecord first second
    (fun store => (store, pathFirst store)) (fun store => (store, pathSecond store))
    (fun store => (runtimeProgram width (wordFirst store)).matrix environment.quantum)
    (fun store => (runtimeProgram width (wordSecond store)).matrix environment.quantum)
    environment head tail Reference state
  refine actual.trans ?_
  have operators := funext fun entry : Store (context width) × (Model.HiddenState × History) =>
    congrArg (fun operator => UnitaryOperator.prodTensor operator (1 : UnitaryOperator Reference))
      (StoredPhase.placement_sequence width (wordFirst entry.1) (wordSecond entry.1)
        environment.quantum).symm
  let actualUpdate (entry : Store (context width) × (Model.HiddenState × History)) :
      Store (context width) × (Model.HiddenState × (History × (first.seq second).Path)) :=
    let result := Circuit.sequenceStoreRecord first second
      (fun store => (store, pathFirst store)) (fun store => (store, pathSecond store)) entry.1
    (result.1, (entry.2.1, (entry.2.2, result.2)))
  have moved := congrArg (fun operator => (state.applyUnitary operator).mapClassical actualUpdate)
    operators
  refine (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _).trans
    (moved.trans ?_)
  exact ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _

private def activeWord (width : Nat) (store : Store (context width)) : NativeCircuit width :=
  Word.PhaseCorrection.Controlled.program (nativeLayout width) .empty
    (NativeFrameControl.control width) (ReusedProduct.Controlled.word width)
    (ReusedProduct.Controlled.different width) true
    (QubitReadouts.mask (store.read (resultInput width)))

private lemma active_realizes (width : Nat) (allowAllocation : Bool)
    (environment : Model.Environment) :
    Realizes (activePhase width allowAllocation) (activeRecord width allowAllocation)
      (activeWord width) environment := by
  intro Reference History _ state
  unfold Circuit.ExecutesStoreUnitaryRecord
  exact (StoredPhase.execute_code width (ReusedProduct.Controlled.word width)
    (ReusedProduct.Controlled.different width) environment Reference state allowAllocation).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma inactive_realizes (width : Nat) (allowAllocation : Bool)
    (environment : Model.Environment) :
    Realizes (inactivePhase width allowAllocation) (inactiveRecord width allowAllocation)
      (fun store => inactiveCorrection width (store.read (resultInput width))) environment := by
  intro Reference History _ state
  unfold Circuit.ExecutesStoreUnitaryRecord
  exact (StoredPhase.execute_zeroCode width (liftedInactiveWord width) (inactive_separated width)
    environment Reference state allowAllocation).trans
    (ExecutionState.executionState_mapClassical_congr_decision _ _ _ (fun _ => rfl) _ _)

private lemma correction_realizes (modulus : Nat) (allowAllocation : Bool)
    (environment : Model.Environment) :
    Realizes (correctionCode modulus allowAllocation) (correctionRecord modulus allowAllocation)
      (fun store => correction modulus (store.read (resultInput modulus.size))) environment := by
  exact realizes_seq
    (realizes_seq (realizes_native (productWord modulus false) allowAllocation environment)
      (realizes_seq (active_realizes modulus.size allowAllocation environment)
        (realizes_native (productWord modulus true) allowAllocation environment)))
    (inactive_realizes modulus.size allowAllocation environment)

/-- The actual fixed program performs exactly the original selected unitary on the full state. -/
lemma code_realizes (operation : InPlaceTarget.Operation) (modulus : Nat)
    (prime : Nat.Prime modulus) (allowAllocation : Bool) (environment : Model.Environment) :
    Realizes (code operation modulus prime allowAllocation)
      (record operation modulus prime allowAllocation)
      (fun store => suffix operation modulus prime (store.read (resultInput modulus.size)))
      environment := by
  have back := realizes_native (backward modulus prime) allowAllocation environment
  have finish := realizes_native (swap modulus.size) allowAllocation environment
  have correct := correction_realizes modulus allowAllocation environment
  cases operation
  · exact realizes_seq (realizes_native (reusedForward modulus prime) allowAllocation environment)
      (realizes_seq correct (realizes_seq back finish))
  · exact realizes_seq back (realizes_seq correct finish)

end

end QuantumAlg.MeasuredUncompute.InPlaceControlled.StoredSuffix
