/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan.Finish.Resources
import all QuantumAlg.Components.Classical.ConstantWord.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Resources

/-!
# Native event and duration budgets of the bounded point scan

Initialization, each possible active round, and final option packing use
independent allowances for the actual native instructions. A latched round
has no events. The public iteration count multiplies the dynamic allowance,
while the stored loop body remains a single circuit expression.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalWorkspace
open scoped BigOperators

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width capacity outputWidth : Nat}

/-- Clearing the latch is one actual Boolean operation. -/
def clearEvent (model : ExecutionModel) [BitWord.Selected model] : Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) (.bit .xor))

/-- The final output materializes both the actual latch and the complete scalar word. -/
def finishEvent (model : ExecutionModel) [BitWord.Selected model] (capacity : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.nominalEncoding (.packOption capacity)))

/-- Constant loading, latch clearing, and infinity initialization are all charged. -/
def initializationEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width capacity : Nat) : ResourcePool model :=
  ConstantWord.envelope model capacity +
    (ResourcePool.singleton (clearEvent model) +
      ResourcePool.ofList (Add.Native.infinityTrace model width))

/-- One active round reserves comparison, complete point addition, and scalar increment. -/
def roundEnvelope (model : ExecutionModel) [BitWord.Selected model]
    (width capacity : Nat) : ResourcePool model :=
  PointEquality.coreEnvelope model width +
    (Add.Native.Runtime.additionEnvelope model width +
      ResourcePool.singleton (ConstantWord.incrementEvent model capacity))

/-- The independent whole-scan allowance includes every public slot and final output packing. -/
def envelope (model : ExecutionModel) [BitWord.Selected model]
    (width capacity outputWidth : Nat) : ResourcePool model :=
  initializationEnvelope model width capacity +
    (ResourcePool.scale (scanBound capacity) (roundEnvelope model width capacity) +
      Finish.envelope model capacity outputWidth)

/-- Equal output width retains the original scan allowance without an added resize. -/
lemma envelope_same (model : ExecutionModel) [BitWord.Selected model] (width capacity : Nat) :
    envelope model width capacity capacity = initializationEnvelope model width capacity +
      (ResourcePool.scale (scanBound capacity) (roundEnvelope model width capacity) +
        ResourcePool.singleton (finishEvent model capacity)) := by
  unfold envelope Finish.envelope
  rw [ite_eq_left rfl]
  rfl

/-- The actual initialization satisfies the allowance for its three sequential components. -/
lemma initialization_pool_le (scratch : Scratch ctx width capacity)
    (path : (initialization (model := model) scratch).Path) :
    (initialization (model := model) scratch).resourcePool path ≤
      initializationEnvelope model width capacity := by
  change ResourcePool.ofList
    ((ConstantWord.circuit (model := model) scratch.counter 0).eventTrace path.1 ++
      ((BitWord.instruction (execution := model) (clearFoundOp scratch)).eventTrace path.2.1 ++
        (Add.Native.infinityInto (model := model) scratch.current).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    BitWord.bitWord_instruction_eventTrace, Add.Native.infinityInto_eventTrace]
  exact add_le_add (ConstantWord.constantWord_pool_le scratch.counter 0 path.1) le_rfl

private lemma advance_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity)
    (path : (advance modulus curveA generator scratch).Path) :
    (advance modulus curveA generator scratch).resourcePool path ≤
      Add.Native.Runtime.additionEnvelope model width +
        ResourcePool.singleton (ConstantWord.incrementEvent model capacity) := by
  change ResourcePool.ofList
    ((Add.Native.Runtime.addInto modulus curveA (read scratch.current) generator
        scratch.current).eventTrace path.1 ++
      (BitWord.instruction (execution := model) (incrementOp scratch)).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace]
  exact add_le_add (Add.Native.Runtime.addInto_pool_le _ _ _ _ _ path.1) le_rfl

/-- Both possible decisions charge only the actual selected round path. -/
lemma round_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (round modulus curveA generator target scratch).Path) :
    (round modulus curveA generator target scratch).resourcePool path ≤
      roundEnvelope model width capacity := by
  cases path with
  | inl path => exact zero_le
  | inr path =>
      change ResourcePool.ofList
        ((PointEquality.Native.compareInto (read scratch.current) target scratch.found).eventTrace
            path.1 ++
          (Circuit.ifBit (read scratch.found) (.id ctx)
            (advance modulus curveA generator scratch)).eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append, PointEquality.Native.compareInto_eventTrace]
      apply add_le_add le_rfl
      cases path.2 with
      | inl selected => exact zero_le
      | inr selected => exact advance_pool_le modulus curveA generator scratch selected

/-- Every actual finite path vector fits one independent active-round allowance per slot. -/
lemma loop_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (path : (loop modulus curveA generator target scratch).Path) :
    (loop modulus curveA generator target scratch).resourcePool path ≤
      ResourcePool.scale (scanBound capacity) (roundEnvelope model width capacity) := by
  suffices ∀ count (selected : (Circuit.iterate count
      (round modulus curveA generator target scratch)).Path),
      (Circuit.iterate count (round modulus curveA generator target scratch)).resourcePool
        selected ≤ ResourcePool.scale count (roundEnvelope model width capacity) from
    this (scanBound capacity) path
  intro count
  induction count with
  | zero => intro selected; exact le_rfl
  | succ count ih =>
      intro selected
      change ResourcePool.ofList ((List.ofFn (fun index : Fin (count + 1) =>
        (round modulus curveA generator target scratch).eventTrace (selected index))).flatten) ≤ _
      rw [List.ofFn_succ, List.flatten_cons, ResourcePool.ofList_append, ResourcePool.scale_succ]
      exact add_le_add (round_pool_le modulus curveA generator target scratch (selected 0))
        (ih (fun index => selected index.succ))

/-- Initialization and output packing surround the same actual bounded loop. -/
lemma body_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (body modulus curveA generator target scratch output).Path) :
    (body modulus curveA generator target scratch output).resourcePool path ≤
      envelope model width capacity outputWidth := by
  change ResourcePool.ofList ((initialization (model := model) scratch).eventTrace path.1 ++
    ((loop modulus curveA generator target scratch).eventTrace path.2.1 ++
      (Finish.into (read scratch.found) (read scratch.counter) output).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append]
  exact add_le_add (initialization_pool_le scratch path.1)
    (add_le_add (loop_pool_le modulus curveA generator target scratch path.2.1)
      (Finish.into_pool_le _ _ _ path.2.2))

/-- Lexical entry and release retain the whole-scan native allowance. -/
lemma into_pool_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (path : (into capacity modulus curveA generator target output).Path) :
    (into capacity modulus curveA generator target output).resourcePool path ≤
      envelope model width capacity outputWidth := by
  exact withCellsFrom_pool_le (Transport.id ctx) (scratchShapes width capacity)
    (fun cells _ transport _ => body (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells)
      (transport.liftWrite output)) (envelope model width capacity outputWidth)
    (fun cells _ transport _ selected => body_pool_le _ _ _ _ _ _ selected) path

/-- Serial initialization includes paid zero loading and both infinity instructions. -/
def initializationDepthBound (duration : Resource.Event model → Nat)
    (width capacity : Nat) : Nat :=
  capacity * (duration (ConstantWord.shiftEvent model capacity) +
    duration (ConstantWord.incrementEvent model capacity)) +
      (duration (clearEvent model) + ((Add.Native.infinityTrace model width).map duration).sum)

/-- An active round retains comparison, addition, and increment dependencies in order. -/
def roundDepthBound (duration : Resource.Event model → Nat) (width capacity : Nat) : Nat :=
  ((PointEquality.coreTrace model width).map duration).sum +
    (Add.Native.Runtime.additionDepthLimit width duration +
      duration (ConstantWord.incrementEvent model capacity))

/-- The complete serial bound charges all public slots and the actual final option instruction. -/
def depthBound (duration : Resource.Event model → Nat) (width capacity outputWidth : Nat) : Nat :=
  initializationDepthBound duration width capacity +
    (scanBound capacity * roundDepthBound duration width capacity +
      Finish.depthBound duration capacity outputWidth)

private lemma initialization_depth_le (scratch : Scratch ctx width capacity)
    (duration : Resource.Event model → Nat)
    (path : (initialization (model := model) scratch).Path) :
    (initialization (model := model) scratch).depth duration path ≤
      initializationDepthBound duration width capacity := by
  change (ConstantWord.circuit (model := model) scratch.counter 0).depth duration path.1 +
    ((BitWord.instruction (execution := model) (clearFoundOp scratch)).depth duration path.2.1 +
      (Add.Native.infinityInto (model := model) scratch.current).depth duration path.2.2) ≤ _
  rw [BitWord.bitWord_instruction_depth, Add.Native.infinityInto_depth]
  exact Nat.add_le_add_right
    (ConstantWord.constantWord_depth_le scratch.counter 0 duration path.1) _

private lemma advance_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (duration : Resource.Event model → Nat)
    (path : (advance modulus curveA generator scratch).Path) :
    (advance modulus curveA generator scratch).depth duration path ≤
      Add.Native.Runtime.additionDepthLimit width duration +
        duration (ConstantWord.incrementEvent model capacity) := by
  change (Add.Native.Runtime.addInto modulus curveA (read scratch.current) generator
      scratch.current).depth duration path.1 +
    (BitWord.instruction (execution := model) (incrementOp scratch)).depth duration path.2 ≤ _
  rw [BitWord.bitWord_instruction_depth]
  exact Nat.add_le_add_right (Add.Native.Runtime.addInto_depth_le _ _ _ _ _ duration path.1) _

/-- Inactive paths take zero time, and active paths use the actual selected addition arm. -/
lemma round_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (duration : Resource.Event model → Nat)
    (path : (round modulus curveA generator target scratch).Path) :
    (round modulus curveA generator target scratch).depth duration path ≤
      roundDepthBound duration width capacity := by
  cases path with
  | inl path => exact Nat.zero_le _
  | inr path =>
      change (PointEquality.Native.compareInto (read scratch.current) target scratch.found).depth
        duration path.1 + (Circuit.ifBit (read scratch.found) (.id ctx)
          (advance modulus curveA generator scratch)).depth duration path.2 ≤ _
      rw [PointEquality.Native.compareInto_depth]
      apply Nat.add_le_add_left
      cases path.2 with
      | inl selected => exact Nat.zero_le _
      | inr selected => exact advance_depth_le modulus curveA generator scratch duration selected

/-- Repeated execution adds actual durations without duplicating the stored circuit body. -/
lemma loop_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (duration : Resource.Event model → Nat)
    (path : (loop modulus curveA generator target scratch).Path) :
    (loop modulus curveA generator target scratch).depth duration path ≤
      scanBound capacity * roundDepthBound duration width capacity := by
  change 0 + ∑ index : Fin (scanBound capacity),
    (round modulus curveA generator target scratch).depth duration (path index) ≤ _
  rw [Nat.zero_add]
  calc
    _ ≤ ∑ _index : Fin (scanBound capacity), roundDepthBound duration width capacity :=
      Finset.sum_le_sum (fun index _ =>
        round_depth_le modulus curveA generator target scratch duration (path index))
    _ = _ := by simp

/-- The complete body respects the same arbitrary native-duration allowance. -/
lemma body_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (duration : Resource.Event model → Nat)
    (path : (body modulus curveA generator target scratch output).Path) :
    (body modulus curveA generator target scratch output).depth duration path ≤
      depthBound duration width capacity outputWidth := by
  change (initialization (model := model) scratch).depth duration path.1 +
    ((loop modulus curveA generator target scratch).depth duration path.2.1 +
      (Finish.into (read scratch.found) (read scratch.counter) output).depth
        duration path.2.2) ≤ _
  exact Nat.add_le_add (initialization_depth_le scratch duration path.1)
    (Nat.add_le_add (loop_depth_le modulus curveA generator target scratch duration path.2.1)
      (Finish.into_depth_le _ _ _ duration path.2.2))

/-- All three persistent lexical cells retain the body's serial native-duration bound. -/
lemma into_depth_le (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width))
    (output : CWriteRef ctx (.option (.unsignedWord outputWidth)))
    (duration : Resource.Event model → Nat)
    (path : (into capacity modulus curveA generator target output).Path) :
    (into capacity modulus curveA generator target output).depth duration path ≤
      depthBound duration width capacity outputWidth := by
  exact withCellsFrom_depth_le (Transport.id ctx) (scratchShapes width capacity)
    (fun cells _ transport _ => body (transport.liftWrite modulus) (transport.liftInput curveA)
      (transport.liftInput generator) (transport.liftInput target) (scratchOfCells cells)
      (transport.liftWrite output)) duration (depthBound duration width capacity outputWidth)
    (fun cells _ transport _ selected => body_depth_le _ _ _ _ _ _ duration selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
