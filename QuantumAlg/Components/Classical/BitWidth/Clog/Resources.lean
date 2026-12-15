/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.BitWidth.Clog.Circuit
import all QuantumAlg.Components.Classical.ConstantWord.Trace
import all QuantumAlg.Core.Execution.Trace

/-!
# Native event and duration accounting for runtime ceiling logarithms

The independent allowance charges every literal threshold loader, comparison
and possible increment. All statements refer to the actual paths of the same
native circuit. They apply to every runtime input, including zero and one.
-/

namespace QuantumAlg.ClassicalRoutines.BitWidth.Clog

noncomputable section

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

/-- The comparison retains its actual declared word width. -/
def comparisonEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model)
    (.wordBinary .lessThan width))

/-- The selected increment uses the same native coordinate as the literal loader. -/
def incrementEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model := ConstantWord.incrementEvent model width

/-- Independent allowance for the two fixed comparison arms. -/
def compareEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.singleton (comparisonEvent model width) +
    ResourcePool.singleton (incrementEvent model width)

/-- A real threshold loader precedes every comparison. -/
def roundEnvelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model := ConstantWord.envelope model width + compareEnvelope model width

/-- Paid result initialization and exactly capacity-plus-one threshold rounds. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (capacity : Nat) :
    ResourcePool model :=
  ConstantWord.envelope model (capacity + 1) +
    ResourcePool.scale (capacity + 1) (roundEnvelope model (capacity + 1))

/-- Each selected sum arm emits precisely the native instructions that it executes. -/
lemma runtimeClog_conditional_eventTrace (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (path : (conditional (model := model) output flag).Path) :
    (conditional (model := model) output flag).eventTrace path =
      match path with
      | Sum.inl _ => [incrementEvent model width]
      | Sum.inr _ => [] := by
  cases path with
  | inl child => exact BitWord.bitWord_instruction_eventTrace (incrementOp output) child
  | inr child => rfl

/-- The true arm costs one increment and the false arm costs no native operation. -/
lemma runtimeClog_conditional_pool_le (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (path : (conditional (model := model) output flag).Path) :
    (conditional (model := model) output flag).resourcePool path ≤
      ResourcePool.singleton (incrementEvent model width) := by
  change ResourcePool.ofList ((conditional (model := model) output flag).eventTrace path) ≤ _
  rw [runtimeClog_conditional_eventTrace]
  cases path with
  | inl child => exact le_rfl
  | inr child => exact zero_le

/-- The comparison is charged before the selected increment. -/
lemma runtimeClog_compare_pool_le (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (path : (compareAndIncrement (model := model) input threshold output flag).Path) :
    (compareAndIncrement (model := model) input threshold output flag).resourcePool path ≤
      compareEnvelope model width := by
  change ResourcePool.ofList
    ((BitWord.instruction (execution := model) (comparisonOp input threshold flag)).eventTrace
      path.1 ++ (conditional (model := model) output flag).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append, BitWord.bitWord_instruction_eventTrace]
  exact add_le_add le_rfl (runtimeClog_conditional_pool_le output flag path.2)

/-- The actual threshold trace includes every original shift and literal increment. -/
lemma runtimeClog_round_eventTrace (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) (path : (round (model := model) input threshold output flag exponent).Path) :
    (round (model := model) input threshold output flag exponent).eventTrace path =
      ConstantWord.loaderTrace model width
        (List.ofFn (ConstantWord.constantBits width (2 ^ exponent))) ++
      ([comparisonEvent model width] ++
        (conditional (model := model) output flag).eventTrace path.2.2) := by
  unfold round ConstantWord.circuit at path ⊢
  change (ConstantWord.fold (model := model) threshold
      (List.ofFn (ConstantWord.constantBits width (2 ^ exponent)))).eventTrace path.1 ++
    ((BitWord.instruction (execution := model) (comparisonOp input threshold flag)).eventTrace
      path.2.1 ++ (conditional (model := model) output flag).eventTrace path.2.2) = _
  rw [ConstantWord.constantFold_eventTrace, BitWord.bitWord_instruction_eventTrace]
  rfl

/-- Every threshold round fits its independent width-only allowance. -/
lemma runtimeClog_round_pool_le (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) (path : (round (model := model) input threshold output flag exponent).Path) :
    (round (model := model) input threshold output flag exponent).resourcePool path ≤
      roundEnvelope model width := by
  change ResourcePool.ofList
    ((ConstantWord.circuit (model := model) threshold (2 ^ exponent)).eventTrace path.1 ++
      (compareAndIncrement (model := model) input threshold output flag).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  exact add_le_add (ConstantWord.constantWord_pool_le threshold _ path.1)
    (runtimeClog_compare_pool_le input threshold output flag path.2)

/-- Every statically stored round contributes its own actual native allowance. -/
lemma runtimeClog_fold_pool_le (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponents : List Nat) : ∀ path : (fold (model := model) input threshold output flag
      exponents).Path,
    (fold (model := model) input threshold output flag exponents).resourcePool path ≤
      ResourcePool.scale exponents.length (roundEnvelope model width) := by
  induction exponents with
  | nil => intro path; exact le_rfl
  | cons exponent rest ih =>
      intro path
      change ResourcePool.ofList
        ((round (model := model) input threshold output flag exponent).eventTrace path.1 ++
          (fold (model := model) input threshold output flag rest).eventTrace path.2) ≤ _
      rw [ResourcePool.ofList_append]
      simp only [List.length_cons, ResourcePool.scale_succ]
      exact add_le_add (runtimeClog_round_pool_le input threshold output flag exponent path.1)
        (ih path.2)

/-- The complete runtime circuit pays initialization and every possible threshold test. -/
lemma runtimeClog_circuit_pool_le (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit)
    (path : (circuit (model := model) capacity input threshold output flag).Path) :
    (circuit (model := model) capacity input threshold output flag).resourcePool path ≤
      envelope model capacity := by
  change ResourcePool.ofList
    ((ConstantWord.circuit (model := model) output 0).eventTrace path.1 ++
      (fold (model := model) input threshold output flag
        (List.range (capacity + 1))).eventTrace path.2) ≤ _
  rw [ResourcePool.ofList_append]
  refine add_le_add (ConstantWord.constantWord_pool_le output 0 path.1) ?_
  simpa only [List.length_range, Circuit.resourcePool] using
    (runtimeClog_fold_pool_le input threshold output flag (List.range (capacity + 1)) path.2)

/-- An independent serial duration reserves both literal loader instructions per bit. -/
def loadDuration (model : ExecutionModel) [BitWord.Selected model] (width : Nat)
    (duration : Resource.Event model → Nat) : Nat :=
  width * (duration (ConstantWord.shiftEvent model width) +
    duration (ConstantWord.incrementEvent model width))

/-- The threshold's duration includes the full loader-to-comparison dependency. -/
def roundDuration (model : ExecutionModel) [BitWord.Selected model] (width : Nat)
    (duration : Resource.Event model → Nat) : Nat :=
  loadDuration model width duration +
    (duration (comparisonEvent model width) + duration (incrementEvent model width))

/-- Only the selected native increment contributes to conditional duration. -/
lemma runtimeClog_conditional_depth_le (output : CWriteRef ctx (.unsignedWord width))
    (flag : CWriteRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (conditional (model := model) output flag).Path) :
    (conditional (model := model) output flag).depth duration path ≤
      duration (incrementEvent model width) := by
  cases path with
  | inl child => exact (BitWord.bitWord_instruction_depth (incrementOp output) duration child).le
  | inr child => exact Nat.zero_le _

/-- A threshold round has the actual serial native duration, within the fixed allowance. -/
lemma runtimeClog_round_depth_le (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponent : Nat) (duration : Resource.Event model → Nat)
    (path : (round (model := model) input threshold output flag exponent).Path) :
    (round (model := model) input threshold output flag exponent).depth duration path ≤
      roundDuration model width duration := by
  change (ConstantWord.circuit (model := model) threshold (2 ^ exponent)).depth duration path.1 +
    ((BitWord.instruction (execution := model) (comparisonOp input threshold flag)).depth
      duration path.2.1 + (conditional (model := model) output flag).depth duration path.2.2) ≤ _
  rw [BitWord.bitWord_instruction_depth]
  exact Nat.add_le_add (ConstantWord.constantWord_depth_le threshold _ duration path.1)
    (Nat.add_le_add_left (runtimeClog_conditional_depth_le output flag duration path.2.2) _)

/-- Every native round remains sequential in the complete duration bound. -/
lemma runtimeClog_fold_depth_le (input : CInputRef ctx (.unsignedWord width))
    (threshold output : CWriteRef ctx (.unsignedWord width)) (flag : CWriteRef ctx .bit)
    (exponents : List Nat) (duration : Resource.Event model → Nat) :
    ∀ path : (fold (model := model) input threshold output flag exponents).Path,
    (fold (model := model) input threshold output flag exponents).depth duration path ≤
      exponents.length * roundDuration model width duration := by
  induction exponents with
  | nil => intro path; exact Nat.zero_le _
  | cons exponent rest ih =>
      intro path
      change (round (model := model) input threshold output flag exponent).depth duration path.1 +
        (fold (model := model) input threshold output flag rest).depth duration path.2 ≤ _
      have first := runtimeClog_round_depth_le input threshold output flag exponent duration path.1
      have later := ih path.2
      simp only [List.length_cons, Nat.succ_mul]
      omega

/-- Paid initialization precedes every stored threshold round in the final duration bound. -/
lemma runtimeClog_circuit_depth_le (capacity : Nat)
    (input : CInputRef ctx (.unsignedWord (capacity + 1)))
    (threshold output : CWriteRef ctx (.unsignedWord (capacity + 1)))
    (flag : CWriteRef ctx .bit) (duration : Resource.Event model → Nat)
    (path : (circuit (model := model) capacity input threshold output flag).Path) :
    (circuit (model := model) capacity input threshold output flag).depth duration path ≤
      loadDuration model (capacity + 1) duration +
        (capacity + 1) * roundDuration model (capacity + 1) duration := by
  change (ConstantWord.circuit (model := model) output 0).depth duration path.1 +
    (fold (model := model) input threshold output flag
      (List.range (capacity + 1))).depth duration path.2 ≤ _
  refine Nat.add_le_add (ConstantWord.constantWord_depth_le output 0 duration path.1) ?_
  simpa only [List.length_range] using
    (runtimeClog_fold_depth_le input threshold output flag (List.range (capacity + 1))
      duration path.2)

end

end QuantumAlg.ClassicalRoutines.BitWidth.Clog
