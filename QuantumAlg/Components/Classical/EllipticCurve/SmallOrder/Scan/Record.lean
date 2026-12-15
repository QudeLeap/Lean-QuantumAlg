/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Scan
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Semantics
import all QuantumAlg.Components.Classical.EllipticCurve.PointEquality.Native.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Core.Execution.Classical.Iteration
import all QuantumAlg.Core.Execution.Store.Ext

/-!
# Complete records of the actual first-match scan loop

The stored comparison selects identity or the actual point-advance record.
Every round carries the actual Store, persistent service state, and complete
branch path. A latched match selects identity on that entire state.
Iteration retains every round's path and arbitrary quantum-reference blocks.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan

open Execution ClassicalAlgorithms.Modular

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} [BitWord.Selected model]
  {environment : model.Environment} {ctx : RuntimeCtx model.kind} {width capacity : Nat}

/-- The scalar increment follows the real in-place point-addition return. -/
def advanceRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (advance (model := model) modulus curveA generator scratch).Path :=
  Circuit.sequenceRecord
    (Add.Native.Runtime.addInto modulus curveA (read scratch.current) generator scratch.current)
    (BitWord.instruction (execution := model) (incrementOp scratch))
    (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
      (read scratch.current) generator scratch.current)
    (Circuit.preserveHiddenRecord
      (BitWord.instructionStep (execution := model) (incrementOp scratch)))

/-- Point advancement consumes the full actual addition record, including aliased point cells. -/
lemma advance_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (Reference : Register)
    {History : Type} [Fintype History] (state : State ctx Reference (model.HiddenState × History)) :
    (advance (model := model) modulus curveA generator scratch).execute environment Reference
      state = state.mapClassical (fun entry =>
        let result := advanceRecord (environment := environment) spec modulus curveA generator
          scratch (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord
  · intro reference history _ input
    exact Add.Native.Runtime.addInto_execute spec modulus curveA (read scratch.current) generator
      scratch.current reference input
  · intro reference history _ input
    exact BitWord.bitWord_instruction_execute (incrementOp scratch) environment input

/-- The actual matching bit selects one of the two fixed child records. -/
def selectRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (generator : CInputRef ctx (PointShape width))
    (scratch : Scratch ctx width capacity) (before : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) ×
      (Circuit.ifBit (read scratch.found) (.id (model := model) ctx)
        (advance modulus curveA generator scratch)).Path :=
  Circuit.conditionalClassicalStep (.id ctx) (advance modulus curveA generator scratch)
    (fun original => (original, ())) (advanceRecord (environment := environment) spec modulus curveA
      generator scratch) (before.1.read (read scratch.found)).toBool before

/-- First record the actual target comparison, then consume that returned comparison bit. -/
def searchRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity) :
    Store ctx × model.HiddenState → (Store ctx × model.HiddenState) ×
      (search (model := model) modulus curveA generator target scratch).Path :=
  Circuit.sequenceRecord
    (PointEquality.Native.compareInto (read scratch.current) target scratch.found)
    (.ifBit (read scratch.found) (.id ctx) (advance modulus curveA generator scratch))
    (Circuit.preserveHiddenRecord
      (PointEquality.Native.compareStep (environment := environment)
        (read scratch.current) target scratch.found))
    (selectRecord (environment := environment) spec modulus curveA generator scratch)

/-- The acceptance decision uses the same Store produced by the real point comparator. -/
lemma search_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (search (model := model) modulus curveA generator target scratch).execute environment Reference
      state = state.mapClassical (fun entry =>
        let result := searchRecord (environment := environment) spec modulus curveA generator
          target scratch (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  apply Circuit.execute_sequenceRecord
  · intro reference history _ input
    exact PointEquality.Native.compareInto_execute (read scratch.current) target scratch.found
      reference input
  · intro reference history _ input
    refine (Circuit.execute_ifBit_mapClassical environment (read scratch.found)
      (.id ctx) (advance modulus curveA generator scratch) (fun original => (original, ()))
      (advanceRecord (environment := environment) spec modulus curveA generator scratch)
      ?_ (advance_execute spec modulus curveA generator scratch)
      reference input).trans ?_
    · intro reference history _ input
      exact (Circuit.execute_id_mapClassical (environment := environment) reference input).trans
        (ExecutionState.executionState_mapClassical_congr _ rfl)
    · exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- A successful comparison retains its actual returned store and the complete current cursor. -/
lemma searchRecord_matched (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState)
    (matched : (PointEquality.Native.compareStep (environment := environment)
      (read scratch.current) target scratch.found before.1).1.read (read scratch.found) =
        .bit true) :
    (searchRecord (environment := environment) spec modulus curveA generator target scratch
      before).1 =
        ((PointEquality.Native.compareStep (environment := environment) (read scratch.current)
          target scratch.found before.1).1, before.2) := by
  simp only [searchRecord, Circuit.sequenceRecord, Circuit.preserveHiddenRecord, selectRecord,
    matched, CShape.Value.toBool, Circuit.conditionalClassicalStep]

/-- A found bit selects the literal identity; otherwise the real search record runs. -/
def roundRecord (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) ×
      (round (model := model) modulus curveA generator target scratch).Path :=
  Circuit.conditionalClassicalStep (.id ctx) (search modulus curveA generator target scratch)
    (fun original => (original, ()))
    (searchRecord (environment := environment) spec modulus curveA generator target scratch)
    (before.1.read (read scratch.found)).toBool before

/-- Every actual round preserves all coherent blocks and its complete chronological branch path. -/
lemma round_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (round (model := model) modulus curveA generator target scratch).execute environment Reference
      state = state.mapClassical (fun entry =>
        let result := roundRecord (environment := environment) spec modulus curveA generator
          target scratch (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical environment (read scratch.found)
    (.id ctx) (search modulus curveA generator target scratch) (fun original => (original, ()))
    (searchRecord (environment := environment) spec modulus curveA generator target scratch)
    ?_ (search_execute spec modulus curveA generator target scratch) Reference state).trans ?_
  · intro reference history _ input
    exact (Circuit.execute_id_mapClassical (environment := environment) reference input).trans
      (ExecutionState.executionState_mapClassical_congr _ rfl)
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Once a match is latched, the actual next round preserves the whole Store and service state. -/
lemma roundRecord_found (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState)
    (found : before.1.read (read scratch.found) = .bit true) :
    (roundRecord (environment := environment) spec modulus curveA generator target scratch
      before).1 = before := by
  simp only [roundRecord, found, CShape.Value.toBool, Circuit.conditionalClassicalStep]

/-- Any number of remaining rounds retains the complete matched state. -/
lemma roundRecord_iterate_found (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (before : Store ctx × model.HiddenState)
    (found : before.1.read (read scratch.found) = .bit true) (count : Nat) :
    (fun input => (roundRecord (environment := environment) spec modulus curveA generator target
      scratch input).1)^[count] before = before :=
  Function.iterate_fixed
    (roundRecord_found spec modulus curveA generator target scratch before found) count

/-- Fixed iteration retains every actual round record on arbitrary subnormalized inputs. -/
lemma loop_execute (spec : ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (generator target : CInputRef ctx (PointShape width)) (scratch : Scratch ctx width capacity)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (loop (model := model) modulus curveA generator target scratch).execute environment Reference
      state = state.mapClassical (fun entry =>
        let record := roundRecord (environment := environment) spec modulus curveA generator
          target scratch
        let result := (fun input => (record input).1)^[scanBound capacity] (entry.1, entry.2.1)
        (result.1, (result.2, (entry.2.2, fun index : Fin (scanBound capacity) =>
          (record ((fun input => (record input).1)^[index.val] (entry.1, entry.2.1))).2)))) :=
  Circuit.execute_iterate_mapClassical environment (round modulus curveA generator target scratch)
    (roundRecord (environment := environment) spec modulus curveA generator target scratch)
    (round_execute spec modulus curveA generator target scratch) (scanBound capacity)
    Reference state

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.SmallOrder.Scan
