/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Classical.EllipticCurve.ScalarMul.Native.Runtime
import all QuantumAlg.Components.Classical.EllipticCurve.Add.Native.Runtime.Complete.Semantics
import all QuantumAlg.Core.Execution.Classical.Composition.Control
import all QuantumAlg.Core.Execution.Store.Read
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Invariant
import all QuantumAlg.Core.Execution.Retained.Composition

/-!
# Complete records for scalar multiplication with runtime arithmetic

The interpreter equation composes the actual complete additions, indexed
stored-bit selection, and finite fold. It retains every caller Store,
quantum-reference block, hidden state, and prior history, including inputs
whose stored modulus is invalid. The mathematical modulus indexes only the
record used to describe this unchanged program.
-/

namespace QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime

open Execution ClassicalAlgorithms.EllipticCurve

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

variable {model : ExecutionModel} {environment : model.Environment} [BitWord.Selected model]
  {ctx : RuntimeCtx model.kind} {width scalarWidth : Nat}

/-- The stored bit selects a fixed child and retains its complete actual path. -/
def scalarSelectedStep (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (bit : CInputRef ctx .bit)
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState) :
    (Store ctx × model.HiddenState) ×
      (scalarSelected modulus curveA point accumulator bit).Path :=
  Circuit.conditionalClassicalStep
    (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator)
      point accumulator) (.id ctx)
    (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
      (Add.Native.classifierRead accumulator) point accumulator)
    (fun before => (before, ())) (entry.1.read bit).toBool entry

/-- The selected actual child determines the returned store. -/
lemma scalarSelectedStep_store (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (bit : CInputRef ctx .bit)
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState) :
    (scalarSelectedStep (environment := environment) spec modulus curveA bit point accumulator
      entry).1.1 =
      if (entry.1.read bit).toBool then
        (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
          (Add.Native.classifierRead accumulator) point accumulator entry).1.1
      else entry.1 := by
  cases choice : (entry.1.read bit).toBool <;>
    simp only [scalarSelectedStep, Circuit.conditionalClassicalStep, choice,
      Bool.false_eq_true, ↓reduceIte]

private lemma scalarSelected_execute (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width)) (bit : CInputRef ctx .bit)
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (scalarSelected modulus curveA point accumulator bit).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := scalarSelectedStep (environment := environment) spec modulus curveA bit
          point accumulator (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) := by
  refine (Circuit.execute_ifBit_mapClassical environment bit
    (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator)
      point accumulator) (.id ctx)
    (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
      (Add.Native.classifierRead accumulator) point accumulator)
    (fun before => (before, ())) ?_ ?_ Reference state).trans ?_
  · intro reference history historyFinite initial
    exact Add.Native.Runtime.addInto_execute spec modulus curveA _ point accumulator
      reference initial
  · intro reference history historyFinite initial
    exact (Circuit.execute_id_mapClassical (environment := environment)
      reference initial).trans (ExecutionState.executionState_mapClassical_congr _ rfl)
  · exact ExecutionState.executionState_mapClassical_congr _ rfl

/-- Doubling returns the actual store on which the same slot reads its original bit. -/
def scalarSlotStep (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) : Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (scalarSlot modulus curveA bits point accumulator
          index).Path :=
  Circuit.sequenceRecord
    (Add.Native.Runtime.addInto modulus curveA (Add.Native.classifierRead accumulator)
      (Add.Native.classifierRead accumulator) accumulator)
    (scalarSelected modulus curveA point accumulator (.vectorGet bits index))
    (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
        (Add.Native.classifierRead
      accumulator)
      (Add.Native.classifierRead accumulator) accumulator)
    (scalarSelectedStep (environment := environment) spec modulus curveA (.vectorGet bits
        index) point accumulator)

/-- Each slot tests its original indexed bit on the actual store returned by doubling. -/
lemma scalarSlotStep_store (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (entry : Store ctx × model.HiddenState) :
    (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator
        index entry).1.1 =
      let doubled := (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus
          curveA
        (Add.Native.classifierRead accumulator)
        (Add.Native.classifierRead accumulator) accumulator entry).1
      if (doubled.1.read (.vectorGet bits index)).toBool then
        (Add.Native.Runtime.addIntoStep (environment := environment) spec modulus curveA
            (Add.Native.classifierRead
          accumulator)
          point accumulator doubled).1.1
      else doubled.1 :=
  scalarSelectedStep_store spec modulus curveA (.vectorGet bits index) point accumulator _

/-- Each literal scalar slot preserves complete quantum-reference blocks and both actual paths. -/
lemma scalarSlot_execute (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (index : Fin scalarWidth) (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (scalarSlot modulus curveA bits point accumulator index).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := scalarSlotStep (environment := environment) spec modulus curveA bits
            point accumulator
          index (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_sequenceRecord (environment := environment) _ _ _ _
    (fun reference {_} _ initial =>
      Add.Native.Runtime.addInto_execute spec modulus curveA _ _ accumulator reference initial)
    (fun reference {_} _ initial =>
      scalarSelected_execute spec modulus curveA (.vectorGet bits index) point accumulator
          reference initial)
    Reference state

/-- The actual scalar fold records every declared slot in increasing finite-index order. -/
def scalarFoldStep (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (scalarFold modulus curveA bits point accumulator).Path :=
  Circuit.forRangeRecord scalarWidth (scalarSlot modulus curveA bits point accumulator)
    (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator)

/-- The actual final store is the chronological fold of all original scalar-slot updates. -/
lemma scalarFoldStep_store (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState) :
    (scalarFoldStep (environment := environment) spec modulus curveA bits point accumulator
        entry).1 =
      (List.ofFn (fun index => fun current =>
        (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator
            index
          current).1)).foldl
          (fun current update => update current) entry :=
  Circuit.forRangeRecord_state scalarWidth (scalarSlot modulus curveA bits point accumulator)
    (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator) entry

/-- Complete actual state evolution follows the original chronological scalar-slot fold. -/
lemma scalarFold_execute (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (scalarFold modulus curveA bits point accumulator).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := scalarFoldStep (environment := environment) spec modulus curveA bits
            point accumulator
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_forRangeRecord (environment := environment) scalarWidth (scalarSlot modulus
      curveA bits
    point accumulator)
    (scalarSlotStep (environment := environment) spec modulus curveA bits point accumulator)
    (fun index reference {_} _ initial =>
      scalarSlot_execute spec modulus curveA bits point accumulator index reference initial)
          Reference state

/-- Record actual infinity initialization before the real scalar fold. -/
def scalarStep (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width)) :
    Store ctx × model.HiddenState →
      (Store ctx × model.HiddenState) × (scalarInto modulus curveA bits point accumulator).Path :=
  Circuit.sequenceRecord (Add.Native.infinityInto accumulator)
    (scalarFold modulus curveA bits point accumulator)
    (Circuit.preserveHiddenRecord (Add.Native.infinityStep (environment := environment)
      accumulator))
    (scalarFoldStep (environment := environment) spec modulus curveA bits point accumulator)

/-- The initialized scalar fold starts from the actual unique infinity write in every store. -/
lemma scalarStep_store (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState) :
    (scalarStep (environment := environment) spec modulus curveA bits point accumulator entry).1 =
      (scalarFoldStep (environment := environment) spec modulus curveA bits point accumulator
        (entry.1.write accumulator (.ellipticCurvePoint true 0 0), entry.2)).1 := by
  change (scalarFoldStep (environment := environment) spec modulus curveA bits point accumulator
    (Circuit.preserveHiddenRecord (Add.Native.infinityStep (environment := environment)
      accumulator) entry).1).1 = _
  rw [show (Circuit.preserveHiddenRecord (Add.Native.infinityStep (environment := environment)
    accumulator) entry).1 =
    (entry.1.write accumulator (.ellipticCurvePoint true 0 0), entry.2) by
      exact Prod.ext (Add.Native.infinityStep_store accumulator entry.1) rfl]

/-- An empty declared scalar executes only initialization and stores the unique infinity code. -/
lemma scalarStep_zero_store (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector 0 .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (entry : Store ctx × model.HiddenState) :
    (scalarStep (environment := environment) spec modulus curveA bits point accumulator entry).1.1 =
      entry.1.write accumulator (.ellipticCurvePoint true 0 0) := by
  rw [scalarStep_store]
  rfl

/-- The original complete scalar program has one interpreter-certified record for every store. -/
lemma scalarInto_execute (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (modulus : CWriteRef ctx (.unsignedWord (width + 1)))
    (curveA : CInputRef ctx (.unsignedWord width))
    (bits : CInputRef ctx (.fixedVector scalarWidth .bit))
    (point : CInputRef ctx (PointShape width)) (accumulator : CWriteRef ctx (PointShape width))
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (model.HiddenState × History)) :
    (scalarInto modulus curveA bits point accumulator).execute environment Reference state =
      state.mapClassical (fun entry =>
        let result := scalarStep (environment := environment) spec modulus curveA bits point
            accumulator
          (entry.1, entry.2.1)
        (result.1.1, (result.1.2, (entry.2.2, result.2)))) :=
  Circuit.execute_sequenceRecord (environment := environment) _ _ _ _
    (fun reference {_} _ initial => by
      refine (Add.Native.infinityInto_execute accumulator reference initial).trans ?_
      exact ExecutionState.executionState_mapClassical_congr _ rfl)
    (fun reference {_} _ initial =>
      scalarFold_execute spec modulus curveA bits point accumulator reference initial)
          Reference state

end

end QuantumAlg.ClassicalRoutines.EllipticCurve.ScalarMul.Native.Runtime
