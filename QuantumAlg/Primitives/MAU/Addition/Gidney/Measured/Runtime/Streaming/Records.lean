/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Program
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Record
import all QuantumAlg.Core.Execution.Store.Read

/-!
# Actual runtime carry records and preservation of the stored offset

Every native bit choice records its actual arm. Every physical vent retains its
outcome and complete reset path, even when a supplied destination is overwritten.
Structural separation from those destinations protects the original offset;
it is not an assumption that a caller has already executed the adder correctly.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- The physical vent outcome is the only nondeterministic datum of a fixed stage. -/
def Outcome (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) : Atom width → Type
  | .compute _ => Unit
  | .extract _ => Unit
  | .vent index _ => Fin (ctx.quantumLayout.wire
      (MeasuredUncompute.placedWire (layout.carryHelper index.val)
        physical ctx sameWires)).dimension
  | .finish _ => Unit

instance outcomeFintype (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (atom : Atom width) :
    Fintype (Outcome layout physical sameWires atom) := by
  cases atom <;> dsimp [Outcome] <;> infer_instance

/-- The same interpreter's complete Store update and selected path for each actual outcome. -/
def atomRecord (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (atom : Atom width) → Store ctx → Outcome layout physical sameWires atom →
      Store ctx × (atomCode (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output atom).Path
  | .compute index, store, _ => bitRecord physical sameWires source (carryPosition index)
      (computeGates layout wide index true) (computeGates layout wide index false) store
  | .extract _, store, _ => (store, ())
  | .vent index positive, store, outcome =>
      Instruction.actualRecord physical sameWires output
        (selectedInstruction layout wide 0 (.vent index positive)) store outcome
  | .finish index, store, _ => bitRecord physical sameWires source (carryPosition index)
      (finishGates layout wide index true) (finishGates layout wide index false) store

/-- Outcomes retain the full chronological measurement order of the actual fixed word. -/
def WordOutcomes (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) : List (Atom width) → Type
  | [] => Unit
  | atom :: rest => Outcome layout physical sameWires atom ×
      WordOutcomes layout physical sameWires rest

instance wordOutcomesFintype (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) :
    (atoms : List (Atom width)) → Fintype (WordOutcomes layout physical sameWires atoms)
  | [] => inferInstanceAs (Fintype Unit)
  | atom :: rest => @instFintypeProd _ _ (outcomeFintype layout physical sameWires atom)
      (wordOutcomesFintype layout physical sameWires rest)

/-- Every successor reads precisely its predecessor's returned Store and keeps both paths. -/
def wordRecord (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    (atoms : List (Atom width)) → Store ctx → WordOutcomes layout physical sameWires atoms →
      Store ctx × (wordCode (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output atoms).Path
  | [], store, _ => (store, ())
  | atom :: rest, store, outcomes =>
      let head := atomRecord layout wide physical sameWires source output atom store outcomes.1
      let tail := wordRecord layout wide physical sameWires source output rest head.1 outcomes.2
      (tail.1, (head.2, tail.2))

/-- Both the actual initial offset path and all later carry/measurement paths are retained. -/
def codeRecord (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : Unit × WordOutcomes layout physical sameWires (word width)) :
    Store ctx × (code (oracles := oracles) (operations := operations)
      (services := services) layout wide physical sameWires source output).Path :=
  let first := offsetRecord layout physical sameWires source store
  let rest := wordRecord layout wide physical sameWires source output (word width)
    first.1 outcomes.2
  (rest.1, (first.2, rest.2))

private lemma finiteOutput_key {dimension : ℕ+} (qubit : dimension = 2)
    (output : CWriteRef ctx (.finite 2)) :
    (Instruction.finiteOutput qubit output).key = output.key := by
  cases qubit
  rfl

/-- The actual physical outcome write preserves any structurally separate source read. -/
lemma atomRecord_read (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (atom : Atom width) (store : Store ctx) (outcome : Outcome layout physical sameWires atom) :
    (atomRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atom store outcome).1.read source =
      store.read source := by
  cases atom with
  | compute => rfl
  | extract => rfl
  | finish => rfl
  | vent index positive =>
      apply Store.read_write_of_not_mem_storageKeys
      simpa only [finiteOutput_key] using separate ⟨index.val - 1, by omega⟩

/-- No chronological outcome overwrite changes the original separate offset word. -/
lemma wordRecord_read (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys) :
    ∀ (atoms : List (Atom width)) (store : Store ctx)
      (outcomes : WordOutcomes layout physical sameWires atoms),
    (wordRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atoms store outcomes).1.read source =
      store.read source := by
  intro atoms
  induction atoms with
  | nil => intros; rfl
  | cons atom rest ih =>
      intro store outcomes
      exact (ih _ outcomes.2).trans
        (atomRecord_read layout wide physical sameWires source output separate
          atom store outcomes.1)

/-- The actual offset comparisons do not write any caller cell. -/
lemma offsetRecord_store (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (store : Store ctx) :
    (offsetRecord (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source store).1 = store := by
  have unchanged (count : Nat) (indices : Fin count → Fin width) (initial : Store ctx) :
      (Circuit.forRangeStoreRecord count
        (fun index => offsetBit (oracles := oracles) (operations := operations)
          (services := services) layout physical sameWires source (indices index))
        (fun index => bitRecord physical sameWires source (indices index)
          [offsetGate layout (indices index)] []) initial).1 = initial := by
    induction count with
    | zero => rfl
    | succ count ih => exact ih (fun index => indices index.succ)
  exact unchanged width id store

/-- The full actual prefix retains the same original stored offset at its output. -/
lemma codeRecord_read (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (store : Store ctx) (outcomes : Unit × WordOutcomes layout physical sameWires (word width)) :
    (codeRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output store outcomes).1.read source =
      store.read source := by
  exact (wordRecord_read layout wide physical sameWires source output separate _ _ outcomes.2).trans
    (congrArg (fun current : Store ctx => current.read source)
      (offsetRecord_store layout physical sameWires source store))

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming
