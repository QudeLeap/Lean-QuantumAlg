/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Retry.Controller
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Retry.Space
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.Model.BitWord.Execution

/-! # Independent native event coordinates of the bounded order controller -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.RetryController

open Execution ClassicalRoutines

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model] {ctx : RuntimeCtx model.kind}

private abbrev wordEvent (label : Resource.ClassicalOpLabel) : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) label)

/-- The control widths fix every possible coordinate before reading the order. -/
def controllerAlphabet (width phaseWidth : Nat) : List (Resource.Event model) :=
  let large := powerBits width phaseWidth
  let counter := countBits width
  [
    wordEvent (.wordResize (width + 1) large),
    wordEvent (.wordBinary .bitXor large),
    wordEvent (.wordBinary .mulLow large),
    wordEvent (.wordBinary .remainder large),
    wordEvent (.wordBinary .equal large),
    wordEvent (.wordBinary .sub large),
    wordEvent (.wordBinary .lessThan large),
    wordEvent (.wordUnary .shiftLeft large),
    wordEvent (.wordUnary .increment large),
    wordEvent (.wordUnary .decrement large),
    wordEvent (.wordBinary .bitXor counter),
    wordEvent (.wordUnary .shiftLeft counter),
    wordEvent (.wordUnary .increment counter),
    wordEvent (.bit .not)
  ]

private def Uses (alphabet : List (Resource.Event model))
    (circuit : Circuit model ctx ctx) : Prop :=
  ∀ path, circuit.eventTrace path ⊆ alphabet

omit [BitWord.Selected model] in
private lemma Uses.seq {alphabet : List (Resource.Event model)}
    {first next : Circuit model ctx ctx} (left : Uses alphabet first) (right : Uses alphabet next) :
    Uses alphabet (first.seq next) := by
  intro path event present
  change event ∈ first.eventTrace path.1 ++ next.eventTrace path.2 at present
  rcases List.mem_append.mp present with member | member
  · exact left path.1 member
  · exact right path.2 member

omit [BitWord.Selected model] in
private lemma Uses.id (alphabet : List (Resource.Event model)) :
    Uses alphabet (.id (model := model) ctx) := by
  intro path event present
  exact (List.not_mem_nil present).elim

omit [BitWord.Selected model] in
private lemma Uses.ifBit {alphabet : List (Resource.Event model)}
    (read : CInputRef ctx .bit) {first second : Circuit model ctx ctx}
    (left : Uses alphabet first) (right : Uses alphabet second) :
    Uses alphabet (.ifBit read first second) := by
  intro path
  cases path with
  | inl selected => exact left selected
  | inr selected => exact right selected

omit [BitWord.Selected model] in
private lemma Uses.iterate {alphabet : List (Resource.Event model)}
    (count : Nat) {body : Circuit model ctx ctx} (each : Uses alphabet body) :
    Uses alphabet (.iterate count body) := by
  intro path event present
  change event ∈ (List.ofFn fun index : Fin count => body.eventTrace (path index)).flatten
    at present
  obtain ⟨trace, somewhere, member⟩ := List.mem_flatten.mp present
  obtain ⟨index, rfl⟩ := List.mem_ofFn.mp somewhere
  exact each (path index) member

private lemma Uses.instruction {alphabet : List (Resource.Event model)} {input output : CShape}
    (op : ClassicalOp input output ctx ctx) (permitted : wordEvent op.label ∈ alphabet) :
    Uses alphabet (BitWord.instruction (execution := model) op) := by
  intro path event present
  rw [BitWord.bitWord_instruction_eventTrace] at present
  exact (List.mem_singleton.mp present).symm ▸ permitted

private lemma Uses.constantFold {alphabet : List (Resource.Event model)} {bits : Nat}
    (output : CWriteRef ctx (.unsignedWord bits)) (digits : List Bool)
    (shift : ConstantWord.shiftEvent model bits ∈ alphabet)
    (increment : ConstantWord.incrementEvent model bits ∈ alphabet) :
    Uses alphabet (ConstantWord.fold (model := model) output digits) := by
  induction digits with
  | nil => exact Uses.id alphabet
  | cons first rest previous =>
      apply Uses.seq ?_ previous
      intro path event present
      rw [ConstantWord.constantWord_append_eventTrace] at present
      cases first
      · exact (List.mem_singleton.mp (by simpa using present)).symm ▸ shift
      · have hit : event = ConstantWord.shiftEvent model bits ∨
            event = ConstantWord.incrementEvent model bits := by simpa using present
        exact hit.elim (fun equal => equal.symm ▸ shift) (fun equal => equal.symm ▸ increment)

private lemma Uses.load {alphabet : List (Resource.Event model)} {bits : Nat}
    (output : CWriteRef ctx (.unsignedWord bits)) (value : Nat)
    (clear : wordEvent (.wordBinary .bitXor bits) ∈ alphabet)
    (shift : ConstantWord.shiftEvent model bits ∈ alphabet)
    (increment : ConstantWord.incrementEvent model bits ∈ alphabet) :
    Uses alphabet (load (model := model) output value) :=
  Uses.seq (Uses.instruction _ clear) (Uses.constantFold _ _ shift increment)

private lemma scans_primes_uses {width phaseWidth : Nat} (frame : Frame ctx width phaseWidth)
    (primes : List Nat) :
    Uses (controllerAlphabet width phaseWidth) (scanPrimes (model := model) frame primes) := by
  induction primes with
  | nil => exact Uses.id _
  | cons head tail later =>
      apply Uses.seq ?_ later
      apply Uses.seq (Uses.load _ _ ?_ ?_ ?_)
        (Uses.seq (Uses.instruction _ ?_) (Uses.seq (Uses.instruction _ ?_) ?_))
      · simp [controllerAlphabet]
      · simp [controllerAlphabet, ConstantWord.shiftEvent]
      · simp [controllerAlphabet, ConstantWord.incrementEvent]
      · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
      · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
      · apply Uses.ifBit _ _ (Uses.id _)
        apply Uses.seq (Uses.instruction _ ?_)
          (Uses.seq (Uses.instruction _ ?_) (Uses.instruction _ ?_))
        · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
        · simp [controllerAlphabet, unaryOp, ClassicalOp.label]
        · simp [controllerAlphabet, binaryOp, ClassicalOp.label]

/-- Every actual controller path emits only the coordinates of the independent alphabet. -/
lemma controller_events_in_alphabet {width phaseWidth : Nat}
    (order : CInputRef ctx (.unsignedWord (width + 1))) (frame : Frame ctx width phaseWidth)
    (path : (into (model := model) order frame).Path) :
    (into (model := model) order frame).eventTrace path ⊆ controllerAlphabet width phaseWidth := by
  have fractionEvents :
      Uses (controllerAlphabet width phaseWidth) (fraction (model := model) order frame) := by
    apply Uses.seq (Uses.instruction _ ?_) (Uses.seq (Uses.instruction _ ?_) ?_)
    · simp [controllerAlphabet, ClassicalOp.label]
    · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
    · apply Uses.seq (Uses.load _ _ ?_ ?_ ?_)
        (Uses.seq (Uses.load _ _ ?_ ?_ ?_) (scans_primes_uses frame _))
      all_goals simp [controllerAlphabet, ConstantWord.shiftEvent, ConstantWord.incrementEvent]
  have beginEvents :
      Uses (controllerAlphabet width phaseWidth) (powersStart (model := model) frame) := by
    apply Uses.seq (Uses.instruction _ ?_)
      (Uses.seq (Uses.load _ _ ?_ ?_ ?_)
        (Uses.seq (Uses.load _ _ ?_ ?_ ?_)
          (Uses.seq (Uses.load _ _ ?_ ?_ ?_)
            (Uses.seq (Uses.load _ _ ?_ ?_ ?_) (Uses.instruction _ ?_)))))
    · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
    · simp [controllerAlphabet]
    · simp [controllerAlphabet, ConstantWord.shiftEvent]
    · simp [controllerAlphabet, ConstantWord.incrementEvent]
    · simp [controllerAlphabet]
    · simp [controllerAlphabet, ConstantWord.shiftEvent]
    · simp [controllerAlphabet, ConstantWord.incrementEvent]
    · simp [controllerAlphabet]
    · simp [controllerAlphabet, ConstantWord.shiftEvent]
    · simp [controllerAlphabet, ConstantWord.incrementEvent]
    · simp [controllerAlphabet]
    · simp [controllerAlphabet, ConstantWord.shiftEvent]
    · simp [controllerAlphabet, ConstantWord.incrementEvent]
    · simp [controllerAlphabet, setRunningOp, ClassicalOp.label]
  have roundEvents :
      Uses (controllerAlphabet width phaseWidth) (retryRound (model := model) frame) := by
    apply Uses.ifBit _ _ (Uses.id _)
    apply Uses.seq (Uses.instruction _ ?_) (Uses.seq (Uses.instruction _ ?_) ?_)
    · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
    · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
    · apply Uses.ifBit _ _ (Uses.id _)
      apply Uses.seq (Uses.instruction _ ?_)
        (Uses.seq (Uses.instruction _ ?_) (Uses.instruction _ ?_))
      · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
      · simp [controllerAlphabet, binaryOp, ClassicalOp.label]
      · simp [controllerAlphabet, unaryOp, ClassicalOp.label]
  exact (Uses.seq fractionEvents (Uses.seq beginEvents (Uses.iterate _ roundEvents))) path

omit [BitWord.Selected model] in
private lemma weightedCount_one_eq_card (pool : ResourcePool model) :
    ResourcePool.weightedCount (fun _ => 1) pool = pool.card := by
  induction pool using Multiset.induction_on with
  | empty => rfl
  | cons event tail previous =>
      simp only [ResourcePool.weightedCount, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons] at previous ⊢
      omega

/-- The real calibration emits at most the independent controller allowance. -/
lemma controller_event_card_le {width phaseWidth : Nat}
    (order : CInputRef ctx (.unsignedWord (width + 1))) (frame : Frame ctx width phaseWidth)
    (path : (into (model := model) order frame).Path) :
    ((into (model := model) order frame).resourcePool path).card ≤
      operationLimit width phaseWidth := by
  have work := QuantumAlg.FiniteCyclicDLP.Binary.Runtime.calibration_operations_le
    (model := model) (n := width) (t := phaseWidth) frame order
    (fun _ => 1) (fun _ => le_rfl) path
  rw [weightedCount_one_eq_card] at work
  exact work

end

end QuantumAlg.FiniteCyclicDLP.Binary.RetryController
