/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Execution
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Streaming.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Native.Resources

/-!
# Actual runtime streaming and the original source instruction sequence

The original constant occurs only in the mathematical comparison with the
actual stored word. Outcome transport preserves the same physical measurements;
complete Store and Kraus agreement retain arbitrary Reference correlations.
Only structural separation of the original source from the real outcome writes
is required. No successful execution or arithmetic action is a caller premise.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming

noncomputable section

open Execution EncodedBit

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {operations : ClassicalOpModel} {services : ClassicalOracleModel}
  {ctx : RuntimeCtx .quantum}

/-- Native outcomes remain Unit and vents retain their same actual physical outcome label. -/
def outcomeEquiv (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (constant : BitVec width) (atom : Atom width) :
    Outcome layout physical sameWires atom ≃
      (selectedInstruction layout wide constant atom).PhysicalOutcome physical sameWires := by
  cases atom <;> exact Equiv.refl _

/-- Chronological outcome transport is a product of the original physical stage bijections. -/
def outcomesEquiv (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (constant : BitVec width) : (atoms : List (Atom width)) →
    WordOutcomes layout physical sameWires atoms ≃ Instruction.WordOutcomes physical sameWires
      (atoms.map (selectedInstruction layout wide constant))
  | [] => Equiv.refl _
  | atom :: rest => Equiv.prodCongr (outcomeEquiv layout wide physical sameWires constant atom)
      (outcomesEquiv layout wide physical sameWires constant rest)

/-- The same physical outcome writes exactly the same full Store in either stage listing. -/
lemma atomRecord_store_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (constant : BitVec width)
    (atom : Atom width) (store : Store ctx) (outcome : Outcome layout physical sameWires atom) :
    (atomRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atom store outcome).1 =
      (Instruction.actualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (selectedInstruction layout wide constant atom) store
        (outcomeEquiv layout wide physical sameWires constant atom outcome)).1 := by
  cases atom <;> rfl

/-- Complete sequential Store agreement allows arbitrary repeated outcome destinations. -/
lemma wordRecord_store_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (constant : BitVec width) :
    ∀ (atoms : List (Atom width)) (store : Store ctx)
      (outcomes : WordOutcomes layout physical sameWires atoms),
    (wordRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atoms store outcomes).1 =
      (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (atoms.map (selectedInstruction layout wide constant)) store
        (outcomesEquiv layout wide physical sameWires constant atoms outcomes)).1 := by
  intro atoms
  induction atoms with
  | nil => intros; rfl
  | cons atom rest ih =>
      intro store outcomes
      change (wordRecord layout wide physical sameWires source output rest
        (atomRecord layout wide physical sameWires source output atom store outcomes.1).1
        outcomes.2).1 = _
      rw [ih, atomRecord_store_agrees layout wide physical sameWires source output constant]
      rfl

/-- Every native gate or physical vent has exactly the original actual-read Kraus operator. -/
lemma atomKraus_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (environment : oracles.Interpretation) (Reference : Register)
    (atom : Atom width) (store : Store ctx) (outcome : Outcome layout physical sameWires atom) :
    atomKraus layout wide physical sameWires source output environment Reference
      atom store outcome =
      Instruction.actualKraus physical sameWires output environment Reference
        (selectedInstruction layout wide (storedWord source store) atom) store
        (outcomeEquiv layout wide physical sameWires (storedWord source store) atom outcome) := by
  cases atom <;> rfl

private lemma atom_read_word (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (atom : Atom width) (store : Store ctx) (outcome : Outcome layout physical sameWires atom) :
    storedWord source (atomRecord (oracles := oracles) (operations := operations)
      (services := services) layout wide physical sameWires source output atom store outcome).1 =
      storedWord source store := by
  unfold storedWord
  rw [atomRecord_read layout wide physical sameWires source output separate]

private lemma word_kraus_constant (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register) (constant : BitVec width) :
    ∀ (atoms : List (Atom width)) (store : Store ctx)
      (outcomes : WordOutcomes layout physical sameWires atoms),
    storedWord source store = constant →
    wordKraus (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output environment Reference atoms store outcomes =
      Instruction.wordActualKraus (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output environment Reference
        (atoms.map (selectedInstruction layout wide constant)) store
        (outcomesEquiv layout wide physical sameWires constant atoms outcomes) := by
  intro atoms
  induction atoms with
  | nil => intros; rfl
  | cons atom rest ih =>
      intro store outcomes read
      have stable := (atom_read_word (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output separate
        atom store outcomes.1).trans read
      have head := atomKraus_agrees layout wide physical sameWires source output environment
        Reference atom store outcomes.1
      rw [read] at head
      change wordKraus layout wide physical sameWires source output environment Reference rest
        (atomRecord layout wide physical sameWires source output atom store outcomes.1).1
        outcomes.2 * _ = _
      rw [ih _ _ stable, head]
      rw [atomRecord_store_agrees layout wide physical sameWires source output constant]
      rfl

/-- The actual chronological products equal the old source listing at the original real read. -/
lemma wordKraus_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register)
    (atoms : List (Atom width)) (store : Store ctx)
    (outcomes : WordOutcomes layout physical sameWires atoms) :
    wordKraus (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output environment Reference atoms store outcomes =
      Instruction.wordActualKraus (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output environment Reference
        (atoms.map (selectedInstruction layout wide (storedWord source store))) store
        (outcomesEquiv layout wide physical sameWires (storedWord source store) atoms outcomes) :=
  word_kraus_constant layout wide physical sameWires source output separate environment Reference
    (storedWord source store) atoms store outcomes rfl

/-- A theorem-side source listing; it never constructs the runtime program. -/
def originalWord (layout : Layout encoding width) (wide : 2 ≤ width) (constant : BitVec width) :
    List (Instruction encoding (width - 2)) :=
  .native (layout.offsetGates constant) ::
    (word width).map (selectedInstruction layout wide constant)

/-- This comparison listing is exactly the original chronological streaming word. -/
lemma originalWord_eq (layout : Layout encoding width) (wide : 2 ≤ width)
    (constant : BitVec width) : originalWord layout wide constant =
      layout.streamingWord wide constant := by
  unfold originalWord Layout.streamingWord
  rw [word_selected]

/-- The original offset has one Unit outcome followed by the identical physical carry tuple. -/
def codeOutcomesEquiv (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires) (constant : BitVec width) :
    (Unit × WordOutcomes layout physical sameWires (word width)) ≃
      Instruction.WordOutcomes physical sameWires (originalWord layout wide constant) :=
  Equiv.prodCongr (Equiv.refl Unit)
    (outcomesEquiv layout wide physical sameWires constant (word width))

/-- The complete actual prefix and original source listing return the identical full Store. -/
lemma codeRecord_store_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) (store : Store ctx)
    (outcomes : Unit × WordOutcomes layout physical sameWires (word width)) :
    (codeRecord (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output store outcomes).1 =
      (Instruction.wordActualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (originalWord layout wide (storedWord source store)) store
        (codeOutcomesEquiv layout wide physical sameWires
          (storedWord source store) outcomes)).1 := by
  change (wordRecord layout wide physical sameWires source output (word width)
    (offsetRecord layout physical sameWires source store).1 outcomes.2).1 = _
  rw [offsetRecord_store]
  exact wordRecord_store_agrees layout wide physical sameWires source output
    (storedWord source store) (word width) store outcomes.2

/-- Complete actual-reference Kraus agreement follows the original prefix, including the offset. -/
lemma codeKraus_agrees (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (environment : oracles.Interpretation) (Reference : Register) (store : Store ctx)
    (outcomes : Unit × WordOutcomes layout physical sameWires (word width)) :
    codeKraus (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output environment Reference store outcomes =
      Instruction.wordActualKraus (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output environment Reference
        (originalWord layout wide (storedWord source store)) store
        (codeOutcomesEquiv layout wide physical sameWires (storedWord source store) outcomes) := by
  unfold codeKraus
  rw [offsetRecord_store, wordKraus_agrees layout wide physical sameWires source output separate]
  rfl

/-- Event order and dependency syntax agree separately from the native matrix equality. -/
lemma atom_resources_agree (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (atom : Atom width) (store : Store ctx) (outcome : Outcome layout physical sameWires atom) :
    let current := atomCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atom
    let original := selectedInstruction layout wide (storedWord source store) atom
    let actual := atomRecord layout wide physical sameWires source output atom store outcome
    let old := Instruction.actualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output original store
      (outcomeEquiv layout wide physical sameWires (storedWord source store) atom outcome)
    current.eventTrace actual.2 =
        (original.circuit physical sameWires output).eventTrace old.2 ∧
      current.eventDepth actual.2 =
        (original.circuit physical sameWires output).eventDepth old.2 := by
  cases atom with
  | compute index =>
      have trace := bitChoice_trace (oracles := oracles) (operations := operations)
        (services := services) physical sameWires source (carryPosition index)
        (computeGates layout wide index true) (computeGates layout wide index false) store
      have depth := bitChoice_depth (oracles := oracles) (operations := operations)
        (services := services) physical sameWires source (carryPosition index)
        (computeGates layout wide index true) (computeGates layout wide index false) store
      have chosen : (if (storedWord source store).getLsbD (carryPosition index).val then
          computeGates layout wide index true else computeGates layout wide index false) =
          layout.computeCarryGates wide (storedWord source store) index :=
        selected_compute layout wide (storedWord source store) index
      exact ⟨trace.trans (congrArg (fun gates : List (GateSpec encoding) =>
        (GateSpec.programList physical oracles gates).eventTrace operations services) chosen),
        depth.trans (congrArg (fun gates : List (GateSpec encoding) =>
          (GateSpec.programList physical oracles gates).eventDepth operations services) chosen)⟩
  | finish index =>
      have trace := bitChoice_trace (oracles := oracles) (operations := operations)
        (services := services) physical sameWires source (carryPosition index)
        (finishGates layout wide index true) (finishGates layout wide index false) store
      have depth := bitChoice_depth (oracles := oracles) (operations := operations)
        (services := services) physical sameWires source (carryPosition index)
        (finishGates layout wide index true) (finishGates layout wide index false) store
      have chosen : (if (storedWord source store).getLsbD (carryPosition index).val then
          finishGates layout wide index true else finishGates layout wide index false) =
          layout.finishCarryGates wide (storedWord source store) index :=
        selected_finish layout wide (storedWord source store) index
      exact ⟨trace.trans (congrArg (fun gates : List (GateSpec encoding) =>
        (GateSpec.programList physical oracles gates).eventTrace operations services) chosen),
        depth.trans (congrArg (fun gates : List (GateSpec encoding) =>
          (GateSpec.programList physical oracles gates).eventDepth operations services) chosen)⟩
  | extract => exact ⟨rfl, rfl⟩
  | vent => exact ⟨rfl, rfl⟩

private lemma word_resources_constant (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys) (constant : BitVec width) :
    ∀ (atoms : List (Atom width)) (store : Store ctx)
      (outcomes : WordOutcomes layout physical sameWires atoms),
    storedWord source store = constant →
    let current := wordCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atoms
    let original := atoms.map (selectedInstruction layout wide constant)
    let actual := wordRecord layout wide physical sameWires source output atoms store outcomes
    let old := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output original store
      (outcomesEquiv layout wide physical sameWires constant atoms outcomes)
    current.eventTrace actual.2 =
        (Instruction.wordCircuit physical sameWires output original).eventTrace old.2 ∧
      current.eventDepth actual.2 =
        (Instruction.wordCircuit physical sameWires output original).eventDepth old.2 := by
  intro atoms
  induction atoms with
  | nil => intros; exact ⟨rfl, rfl⟩
  | cons atom rest ih =>
      intro store outcomes read
      have stable := (atom_read_word (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output separate
        atom store outcomes.1).trans read
      have tail := ih _ outcomes.2 stable
      have head := atom_resources_agree (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output atom store outcomes.1
      dsimp only at head tail ⊢
      rw [read] at head
      let newHead := atomRecord (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output atom store outcomes.1
      let newTail := wordRecord (oracles := oracles) (operations := operations)
        (services := services) layout wide physical sameWires source output rest
        newHead.1 outcomes.2
      let oldHead := Instruction.actualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (selectedInstruction layout wide constant atom) store
        (outcomeEquiv layout wide physical sameWires constant atom outcomes.1)
      let oldTail := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
        (services := services) physical sameWires output
        (rest.map (selectedInstruction layout wide constant)) oldHead.1
        (outcomesEquiv layout wide physical sameWires constant rest outcomes.2)
      constructor
      · change (atomCode layout wide physical sameWires source output atom).eventTrace newHead.2 ++
          (wordCode layout wide physical sameWires source output rest).eventTrace newTail.2 =
          (Instruction.circuit physical sameWires output
            (selectedInstruction layout wide constant atom)).eventTrace oldHead.2 ++
          (Instruction.wordCircuit physical sameWires output
            (rest.map (selectedInstruction layout wide constant))).eventTrace oldTail.2
        dsimp only [newHead, newTail, oldHead, oldTail]
        rw [head.1, tail.1]
        rw [atomRecord_store_agrees layout wide physical sameWires source output constant]
      · change DepthExpr.seq
          ((atomCode layout wide physical sameWires source output atom).eventDepth newHead.2)
          ((wordCode layout wide physical sameWires source output rest).eventDepth newTail.2) =
          DepthExpr.seq
          ((Instruction.circuit physical sameWires output
            (selectedInstruction layout wide constant atom)).eventDepth oldHead.2)
          ((Instruction.wordCircuit physical sameWires output
            (rest.map (selectedInstruction layout wide constant))).eventDepth oldTail.2)
        dsimp only [newHead, newTail, oldHead, oldTail]
        rw [head.2, tail.2]
        rw [atomRecord_store_agrees layout wide physical sameWires source output constant]

/-- The actual recorded word retains exactly the original event order and dependency syntax. -/
lemma word_resources_agree (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys)
    (atoms : List (Atom width)) (store : Store ctx)
    (outcomes : WordOutcomes layout physical sameWires atoms) :
    let current := wordCode (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output atoms
    let original := atoms.map (selectedInstruction layout wide (storedWord source store))
    let actual := wordRecord layout wide physical sameWires source output atoms store outcomes
    let old := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output original store
      (outcomesEquiv layout wide physical sameWires (storedWord source store) atoms outcomes)
    current.eventTrace actual.2 =
        (Instruction.wordCircuit physical sameWires output original).eventTrace old.2 ∧
      current.eventDepth actual.2 =
        (Instruction.wordCircuit physical sameWires output original).eventDepth old.2 :=
  word_resources_constant layout wide physical sameWires source output separate
    (storedWord source store) atoms store outcomes rfl


private lemma offset_resources_agree (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (store : Store ctx) :
    let current := offsetCode (oracles := oracles) (operations := operations) (services := services)
      layout physical sameWires source
    let actual := offsetRecord layout physical sameWires source store
    let original := native (oracles := oracles) physical sameWires
      (layout.offsetGates (storedWord source store))
    current.eventTrace actual.2 = original.eventTrace operations services ∧
      ∀ duration, DepthExpr.depthEval duration (current.eventDepth actual.2) =
        DepthExpr.depthEval duration (original.eventDepth operations services) := by
  let body := offsetBit (oracles := oracles) (operations := operations) (services := services)
    layout physical sameWires source
  let records := fun index => bitRecord (oracles := oracles) (operations := operations)
    (services := services) physical sameWires source index [offsetGate layout index] []
  let gates := fun (count : Nat) (indices : Fin count → Fin width) =>
    (List.ofFn fun index => if (storedWord source store).getLsbD (indices index).val
      then [offsetGate layout (indices index)] else []).flatten
  have rangeAgreement (count : Nat) (indices : Fin count → Fin width) :
      let current := Circuit.forRange count (fun index => body (indices index))
      let record := Circuit.forRangeStoreRecord count (fun index => body (indices index))
        (fun index => records (indices index)) store
      current.eventTrace record.2 =
          (native physical sameWires (gates count indices)).eventTrace operations services ∧
        ∀ duration, DepthExpr.depthEval duration (current.eventDepth record.2) =
          DepthExpr.depthEval duration
            ((native physical sameWires (gates count indices)).eventDepth operations services) := by
    induction count with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ count ih =>
        have tail := ih (fun index => indices index.succ)
        let first := if (storedWord source store).getLsbD (indices 0).val then
          [offsetGate layout (indices 0)] else []
        have firstTrace : (body (indices 0)).eventTrace (records (indices 0) store).2 =
            (native physical sameWires first).eventTrace operations services :=
          bitChoice_trace physical sameWires source (indices 0) [offsetGate layout (indices 0)]
            [] store
        have firstDepth : (body (indices 0)).eventDepth (records (indices 0) store).2 =
            (native physical sameWires first).eventDepth operations services :=
          bitChoice_depth physical sameWires source (indices 0) [offsetGate layout (indices 0)]
            [] store
        dsimp only at tail ⊢
        constructor
        · change (body (indices 0)).eventTrace (records (indices 0) store).2 ++
            (Circuit.forRange count (fun index => body (indices index.succ))).eventTrace
              (Circuit.forRangeStoreRecord count (fun index => body (indices index.succ))
                (fun index => records (indices index.succ)) store).2 = _
          rw [firstTrace, tail.1]
          simp only [gates, List.ofFn_succ, List.flatten_cons, native_append_eventTrace]
          rfl
        · intro duration
          change DepthExpr.depthEval duration
              ((body (indices 0)).eventDepth (records (indices 0) store).2) +
            DepthExpr.depthEval duration
              ((Circuit.forRange count (fun index => body (indices index.succ))).eventDepth
                (Circuit.forRangeStoreRecord count (fun index => body (indices index.succ))
                  (fun index => records (indices index.succ)) store).2) = _
          rw [firstDepth, tail.2]
          simp only [gates, List.ofFn_succ, List.flatten_cons, native_append_depthEval]
          rfl
  simpa only [offsetCode, offsetRecord, body, records, gates, Layout.offsetGates, offsetGate,
    id_eq] using rangeAgreement width id

/-- The complete prefix preserves the original event ledger and arbitrary duration evaluations. -/
lemma code_resources_agree (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (separate : ∀ index, (output index).key ∉ source.storageKeys) (store : Store ctx)
    (outcomes : Unit × WordOutcomes layout physical sameWires (word width)) :
    let current := code (oracles := oracles) (operations := operations) (services := services)
      layout wide physical sameWires source output
    let actual := codeRecord layout wide physical sameWires source output store outcomes
    let original := originalWord layout wide (storedWord source store)
    let old := Instruction.wordActualRecord (oracles := oracles) (operations := operations)
      (services := services) physical sameWires output original store
      (codeOutcomesEquiv layout wide physical sameWires (storedWord source store) outcomes)
    current.eventTrace actual.2 =
        (Instruction.wordCircuit physical sameWires output original).eventTrace old.2 ∧
      ∀ duration, DepthExpr.depthEval duration (current.eventDepth actual.2) =
        DepthExpr.depthEval duration
          ((Instruction.wordCircuit physical sameWires output original).eventDepth old.2) := by
  have first := offset_resources_agree (oracles := oracles) (operations := operations)
    (services := services) layout physical sameWires source store
  have later := word_resources_agree (oracles := oracles) (operations := operations)
    (services := services) layout wide physical sameWires source output separate
    (word width) store outcomes.2
  dsimp only at first later ⊢
  constructor
  · change (offsetCode layout physical sameWires source).eventTrace
        (offsetRecord layout physical sameWires source store).2 ++
      (wordCode layout wide physical sameWires source output (word width)).eventTrace
        (wordRecord layout wide physical sameWires source output (word width)
          (offsetRecord layout physical sameWires source store).1 outcomes.2).2 = _
    rw [offsetRecord_store, first.1, later.1]
    rfl
  · intro duration
    change DepthExpr.depthEval duration ((offsetCode layout physical sameWires source).eventDepth
        (offsetRecord layout physical sameWires source store).2) +
      DepthExpr.depthEval duration
        ((wordCode layout wide physical sameWires source output (word width)).eventDepth
          (wordRecord layout wide physical sameWires source output (word width)
            (offsetRecord layout physical sameWires source store).1 outcomes.2).2) = _
    rw [offsetRecord_store, first.2, later.2]
    rfl


end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Streaming
