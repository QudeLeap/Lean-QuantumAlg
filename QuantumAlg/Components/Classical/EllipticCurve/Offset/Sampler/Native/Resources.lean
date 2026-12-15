/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.Offset.Sampler.Native
import all QuantumAlg.Components.Classical.TerminalDecode.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Resources

/-!
# Actual native events and durations of stored-order sampling

The bound contains the real random-bit coordinate, both possible decoder
instructions per source bit, and all six deterministic word instructions.
Every arithmetic width is the width actually used by the corresponding leaf.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native

open Execution ClassicalWorkspace

noncomputable section

/-- The six deterministic operations surround the actual random draw and decoder. -/
def prefixEvents (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    List (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .copy (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .decrement (width + 1)))]

/-- The actual work is widened before reduction and narrowed only after increment. -/
def suffixEvents (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    List (Resource.Event model) :=
  [.classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize width (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordBinary .remainder (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordUnary .increment (width + 1))),
    .classicalOperation (BitWord.selectedCoordinate (execution := model)
      (.wordResize (width + 1) width))]

/-- Uniform sampling is one real width-indexed native event. -/
def randomEvent (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    Resource.Event model :=
  .classicalOperation (BitWord.selectedCoordinate (execution := model) (.randomBits width))

/-- The independent pool includes all native arithmetic and both decoder alternatives. -/
def envelope (model : ExecutionModel) [BitWord.Selected model] (width : Nat) :
    ResourcePool model :=
  ResourcePool.ofList (prefixEvents model width) +
    (ResourcePool.singleton (randomEvent model width) +
      (TerminalDecode.envelope (model := model) width +
        ResourcePool.ofList (suffixEvents model width)))

variable {model : ExecutionModel} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width : Nat}

private lemma prefix_trace (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width))
    (path : (orderPrefix (model := model) order cells).Path) :
    (orderPrefix (model := model) order cells).eventTrace path = prefixEvents model width := by
  change (BitWord.instruction (execution := model) (copyOrderOp order cells)).eventTrace path.1 ++
    (BitWord.instruction (execution := model) (decrementOp cells)).eventTrace path.2 = _
  rw [BitWord.bitWord_instruction_eventTrace, BitWord.bitWord_instruction_eventTrace]
  rfl

private lemma suffix_pool_le (cells : Cells ctx (shapes width))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (suffix (model := model) cells output).Path) :
    (suffix (model := model) cells output).resourcePool path ≤
      TerminalDecode.envelope (model := model) width +
        ResourcePool.ofList (suffixEvents model width) := by
  change ResourcePool.ofList
    ((TerminalDecode.into (model := model) .bigEndian
      (readCell (sampleCell cells)) (decodedCell cells)).eventTrace path.1 ++
      ((BitWord.instruction (execution := model) (widenOp cells)).eventTrace path.2.1 ++
        ((BitWord.instruction (execution := model) (remainderOp cells)).eventTrace path.2.2.1 ++
          ((BitWord.instruction (execution := model) (incrementOp cells)).eventTrace
            path.2.2.2.1 ++
            (BitWord.instruction (execution := model) (finishOp cells output)).eventTrace
              path.2.2.2.2)))) ≤ _
  rw [ResourcePool.ofList_append]
  simp only [BitWord.bitWord_instruction_eventTrace]
  exact add_le_add
    (TerminalDecode.terminalDecode_intoFromBitRefs_pool_le .bigEndian
      (fun index => .bitsGet (readCell (sampleCell cells)) index) (decodedCell cells) path.1)
    le_rfl

/-- The complete actual body pays for sampling, every decoder bit, and all arithmetic. -/
lemma body_pool_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width))
    (path : (body (model := model) order cells output).Path) :
    (body (model := model) order cells output).resourcePool path ≤ envelope model width := by
  change ResourcePool.ofList ((orderPrefix (model := model) order cells).eventTrace path.1 ++
    ((BitWord.Random.code (execution := model) (sampleCell cells)).eventTrace path.2.1 ++
      (suffix (model := model) cells output).eventTrace path.2.2)) ≤ _
  rw [ResourcePool.ofList_append, ResourcePool.ofList_append,
    prefix_trace, BitWord.Random.randomCode_eventTrace]
  exact add_le_add le_rfl (add_le_add le_rfl (suffix_pool_le cells output path.2.2))

/-- Lexical allocation retains the actual event bound for every released sampler path. -/
lemma into_pool_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width))
    (path : (into (model := model) order output).Path) :
    (into (model := model) order output).resourcePool path ≤ envelope model width := by
  exact withCellsFrom_pool_le (Transport.id ctx) (shapes width)
    (fun cells _ transport _ => body (model := model) (transport.liftInput order)
      cells (transport.liftWrite output)) (envelope model width)
    (fun cells _ transport _ selected => body_pool_le _ _ _ selected) path

/-- Every actual event contributes its duration in the serial arithmetic dependency chain. -/
def depthBound (duration : Resource.Event model → Nat) (width : Nat) : Nat :=
  ((prefixEvents model width).map duration).sum +
    (duration (randomEvent model width) +
      (width * (duration (TerminalDecode.shiftEvent width) +
        duration (TerminalDecode.incrementEvent width)) +
        ((suffixEvents model width).map duration).sum))

private lemma random_depth (output : CWriteRef ctx (.bits width))
    (duration : Resource.Event model → Nat)
    (path : (BitWord.Random.code (execution := model) output).Path) :
    (BitWord.Random.code (execution := model) output).depth duration path =
      duration (randomEvent model width) := by
  cases model with
  | classical operations services =>
      have same := BitWord.Selected.operations_eq (execution := .classical operations services)
      change operations = BitWord.model at same
      cases same
      rfl
  | quantum gates oracles operations services =>
      have same := BitWord.Selected.operations_eq
        (execution := .quantum gates oracles operations services)
      change operations = BitWord.model at same
      cases same
      rfl

private lemma suffix_depth_le (cells : Cells ctx (shapes width))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (suffix (model := model) cells output).Path) :
    (suffix (model := model) cells output).depth duration path ≤
      width * (duration (TerminalDecode.shiftEvent width) +
        duration (TerminalDecode.incrementEvent width)) +
        ((suffixEvents model width).map duration).sum := by
  change (TerminalDecode.into (model := model) .bigEndian
    (readCell (sampleCell cells)) (decodedCell cells)).depth duration path.1 +
      ((BitWord.instruction (execution := model) (widenOp cells)).depth duration path.2.1 +
        ((BitWord.instruction (execution := model) (remainderOp cells)).depth
          duration path.2.2.1 +
          ((BitWord.instruction (execution := model) (incrementOp cells)).depth
            duration path.2.2.2.1 +
            (BitWord.instruction (execution := model) (finishOp cells output)).depth
              duration path.2.2.2.2))) ≤ _
  simp only [BitWord.bitWord_instruction_depth, suffixEvents, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  exact Nat.add_le_add_right
    (TerminalDecode.terminalDecode_intoFromBitRefs_depth_le .bigEndian
      (fun index => .bitsGet (readCell (sampleCell cells)) index) (decodedCell cells)
      duration path.1) _

/-- The actual prefix, random operation and arithmetic suffix run in dependency order. -/
lemma body_depth_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (cells : Cells ctx (shapes width)) (output : CWriteRef ctx (.unsignedWord width))
    (duration : Resource.Event model → Nat)
    (path : (body (model := model) order cells output).Path) :
    (body (model := model) order cells output).depth duration path ≤ depthBound duration width := by
  change ((BitWord.instruction (execution := model) (copyOrderOp order cells)).depth
      duration path.1.1 +
    (BitWord.instruction (execution := model) (decrementOp cells)).depth duration path.1.2) +
      ((BitWord.Random.code (execution := model) (sampleCell cells)).depth duration path.2.1 +
        (suffix (model := model) cells output).depth duration path.2.2) ≤ _
  rw [BitWord.bitWord_instruction_depth, BitWord.bitWord_instruction_depth, random_depth]
  simpa only [depthBound, prefixEvents, copyOrderOp, decrementOp, ClassicalOp.label,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] using
    Nat.add_le_add_left (Nat.add_le_add_left
      (suffix_depth_le cells output duration path.2.2) (duration (randomEvent model width)))
      (duration (.classicalOperation
        (BitWord.selectedCoordinate (execution := model) (.wordUnary .copy (width + 1)))) +
        duration (.classicalOperation
          (BitWord.selectedCoordinate (execution := model) (.wordUnary .decrement (width + 1)))))

/-- Releasing private cells preserves the serial duration bound of the same native code. -/
lemma into_depth_le (order : CInputRef ctx (.unsignedWord (width + 1)))
    (output : CWriteRef ctx (.unsignedWord width)) (duration : Resource.Event model → Nat)
    (path : (into (model := model) order output).Path) :
    (into (model := model) order output).depth duration path ≤ depthBound duration width := by
  exact withCellsFrom_depth_le (Transport.id ctx) (shapes width)
    (fun cells _ transport _ => body (model := model) (transport.liftInput order)
      cells (transport.liftWrite output)) duration (depthBound duration width)
    (fun cells _ transport _ selected => body_depth_le _ _ _ duration selected) path

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.OffsetSampler.Native
