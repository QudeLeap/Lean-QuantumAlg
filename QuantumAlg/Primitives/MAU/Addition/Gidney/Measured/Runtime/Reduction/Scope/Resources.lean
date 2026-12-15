/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Syntax.Resources
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Restoration
import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Resources
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Space
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Induction
import all QuantumAlg.Core.Execution.Composition.Resources

/-!
# Actual scoped syntax and complete classical storage of the runtime modular row

Each real workspace node and the identity embedding count in syntax. The
original physical quantum bank remains live, while the complete scratch and
measurement bank contributes its actual classical width. BitWord event counts
are separate from arbitrary-duration classical timing.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope

noncomputable section

open Execution ClassicalWorkspace Instrument ClassicalRoutines.CounterDispatch

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

private lemma allocation_size_le {model : ExecutionModel} {outer ctx : RuntimeCtx model.kind}
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape) (amount : Nat) :
    ∀ (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes),
      cells.Distinct → (innerTransport : Transport outer inner) →
      cells.TransportSeparated innerTransport → outer.quantumWires = inner.quantumWires →
      WorkspacePrefix ctx inner → Circuit model inner inner),
      (∀ {inner} cells distinct innerTransport separated innerSame extension,
        (body (inner := inner) cells distinct innerTransport separated innerSame extension).size ≤
          amount) →
      (withCellsWithQuantumWiresFrom transport same shapes body).size ≤
        shapes.length + amount := by
  induction shapes generalizing ctx amount with
  | nil =>
      intro body bounded
      simpa only [withCellsWithQuantumWiresFrom, List.length_nil, Nat.zero_add] using
        bounded Cells.nil (by trivial) transport
          (Cells.workspaceCells_transportSeparated_nil transport) same (WorkspacePrefix.refl ctx)
  | cons shape shapes ih =>
      intro body bounded
      rw [withCellsWithQuantumWiresFrom]
      calc
        _ ≤ shapes.length + (1 + amount) := ih transport same (1 + amount) _ (by
          intro inner cells distinct innerTransport separated innerSame extension
          change 1 + (body _ _ _ _ _ _).size ≤ 1 + amount
          exact Nat.add_le_add_left (bounded _ _ _ _ _ _) 1)
        _ = (shape :: shapes).length + amount := by
          simp only [List.length_cons]
          omega

/-- The complete allocator spine, identity embedding and both stored quantum arms are charged. -/
lemma program_size (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) :
    (program (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).size ≤
        372 * width + 92 * (width - 1) + (width - 2) + 113 := by
  unfold program withCellsWithQuantumWires
  have bound := allocation_size_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (shapes width) (372 * width + 92 * (width - 1) + 110)
    (continuation layout wide physical sameWires modulus offset) (by
      intro inner cells distinct transport fresh same extension
      have innerBound := code_size (oracles := oracles) (services := services)
        layout wide physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
        (bank cells distinct).output
      change 1 + (body (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset cells distinct transport same).size ≤ _
      change (body (oracles := oracles) (services := services)
        layout wide physical sameWires modulus offset cells distinct transport same).size ≤ _
          at innerBound
      omega)
  exact bound.trans (by rw [shapes_length]; omega)

/-- The two words, test bit and reused measurement bank are all actual classical live storage. -/
lemma shapes_space (width : Nat) :
    ((shapes width).map (SpacePool.ofShape (kind := .quantum))).sum =
      SpacePool.ofShape (.bits (2 * width + 1 + (width - 2))) := by
  ext axis
  cases axis with
  | classicalBits =>
      have two : Nat.clog 2 2 = 1 := by decide
      simp [shapes, List.ofFn_const, SpacePool.ofShape, CShape.bitWidth, two]
      omega
  | quantumSystems dimension =>
      simp [shapes, List.ofFn_const, SpacePool.ofShape]

/-- The resident peak charges all actual classical cells and no additional physical quantum wire.
-/
lemma program_resident_le (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    (program layout wide physical sameWires modulus offset).peakResidentSpace path ≤
      SpacePool.ofShape (.bits (2 * width + 1 + (width - 2))) + ctx.residentSpace := by
  unfold program withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_resident_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (shapes width)
    (continuation layout wide physical sameWires modulus offset) 0 (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [continuation] at selected ⊢
      change Circuit.peakResidentSpace (Circuit.embed (ContextEmbedding.identity inner)
        (body (oracles := oracles) (services := services)
          layout wide physical sameWires modulus offset cells distinct transport same))
            selected ≤ 0 + inner.residentSpace
      rw [Circuit.peakResidentSpace_embed, zero_add]) path
  rw [shapes_space] at bound
  simpa only [add_zero] using bound

/-- The same actual scratch and record cells have auxiliary lifetime through both measurements. -/
lemma program_auxiliary_le (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    (program layout wide physical sameWires modulus offset).peakAuxiliarySpace path ≤
      SpacePool.ofShape (.bits (2 * width + 1 + (width - 2))) + ctx.auxiliarySpace := by
  unfold program withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_auxiliary_le
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (shapes width)
    (continuation layout wide physical sameWires modulus offset) 0 (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [continuation] at selected ⊢
      change Circuit.peakAuxiliarySpace (Circuit.embed (ContextEmbedding.identity inner)
        (body (oracles := oracles) (services := services)
          layout wide physical sameWires modulus offset cells distinct transport same))
            selected ≤ 0 + inner.auxiliarySpace
      rw [Circuit.peakAuxiliarySpace_embed, zero_add]) path
  rw [shapes_space] at bound
  simpa only [add_zero] using bound

/-- Every full retained path pays its actual two or nine operations even on a zero-operator arm. -/
lemma actual_classicalOperations (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let code := program layout wide physical sameWires modulus offset
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      classicalOperations (code.eventTrace (chosen.2.2.record original outcome).2) ≤ 9 := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome,
        classicalOperations (code.eventTrace (chosen.2.2.record original outcome).2) ≤ 9
  unfold program actual recordedWithCells withCellsWithQuantumWires
  apply recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    have counted := code_classicalOperations (oracles := oracles) (services := services)
      layout wide physical (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
      (bank cells distinct).output
      (separated cells distinct transport fresh modulus offset).toBodySeparated original.1 outcome
    change classicalOperations ((Reduction.code layout wide physical
      (sameWires.trans (quantumLayout_wires_of_quantumWires same))
      (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
      (bank cells distinct).output).eventTrace
        (codeRecord layout wide physical
          (sameWires.trans (quantumLayout_wires_of_quantumWires same))
          (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
          (bank cells distinct).output original.1 outcome).2) ≤ 9
    rw [counted]
    cases outcome.2 with
    | inl => exact (by decide : 2 ≤ 9)
    | inr => exact Nat.le_refl 9

/-- A path of the fixed original row is produced by its actual full outcome record. -/
def OriginalResources (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width) (modulus offset : BitVec width)
    (events : List (Resource.Event (.quantum AlgorithmGate.model oracles BitWord.model services)))
    (time : Nat) : Prop :=
  ∃ (inner : RuntimeCtx .quantum)
    (same : physical.toQuantum.wires = inner.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef inner (.finite 2)) (store : Store inner)
    (outcomes : Instruction.WordOutcomes physical same (layout.modularWord wide modulus offset)),
    let code := Instruction.wordCircuit (oracles := oracles) (operations := BitWord.model)
      (services := services) physical same output (layout.modularWord wide modulus offset)
    let original := Instruction.wordActualRecord (oracles := oracles) (operations := BitWord.model)
      (services := services) physical same output (layout.modularWord wide modulus offset)
      store outcomes
    quantumEvents events = quantumEvents (code.eventTrace original.2) ∧
      time = code.depth Resource.Event.quantumDuration original.2

/-- A selected real branch retains the same old record resources; an unselected arm has zero K.
This is not an all-Path envelope and does not remove the unselected arm's resource charges.
-/
lemma localCode_quantumResources (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (bank : RecordBank ctx (width - 2))
    (separate : Separated modulus offset scratch bank.output)
    (environment : oracles.Interpretation) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    let code := Reduction.code (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch bank.output
    let record := codeRecord (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch bank.output store outcomes
    localCode (services := services) layout wide physical sameWires modulus offset scratch
      bank.output environment store outcomes = 0 ∨
      OriginalResources layout wide physical (storedWord modulus store) (storedWord offset store)
        (code.eventTrace record.2) (code.depth Resource.Event.quantumDuration record.2) := by
  dsimp only
  rcases outcomes with ⟨⟨⟩, selected⟩
  cases selected with
  | inl zero =>
      cases zero
      by_cases absent : storedWord offset store = 0
      · right
        have resource := code_quantumResources_zero (oracles := oracles) (services := services)
          layout wide physical sameWires modulus offset scratch bank.output store
        unfold OriginalResources
        rw [absent]
        simp only [Measured.Reduction.Layout.modularWord]
        exact ⟨ctx, sameWires, bank.output, store, (), resource⟩
      · exact Or.inl (by simp only [localCode, ite_eq_right absent])
  | inr running =>
      by_cases absent : storedWord offset store = 0
      · exact Or.inl (by simp only [localCode, ite_eq_left absent])
      · right
        obtain ⟨oldOutcomes, resource⟩ := code_quantumResources_nonzero
          (oracles := oracles) (services := services) layout wide physical sameWires
          modulus offset
          scratch bank.output separate store absent running
        exact ⟨ctx, sameWires, bank.output, _, oldOutcomes, resource⟩

/-- The actual outer path has the selected original row's resources or the literal zero operator.
The witness and the coherent action consume the same complete retained outcome, including both
measurements. All incoming Store and service-state correlations remain present.
-/
lemma actual_quantumResources (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx) :
    let code := program layout wide physical sameWires modulus offset
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      OriginalResources layout wide physical
        (storedWord modulus before) (storedWord offset before)
        (code.eventTrace (chosen.2.2.record (before, hidden) outcome).2)
        (code.depth Resource.Event.quantumDuration
          (chosen.2.2.record (before, hidden) outcome).2) := by
  let property := fun {inner : RuntimeCtx .quantum} (transport : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, transport.ReadsAs before original.1 →
        chosen.2.2.operator original outcome = 0 ∨
          OriginalResources layout wide physical
            (storedWord modulus before) (storedWord offset before)
            (code.eventTrace (chosen.2.2.record original outcome).2)
            (code.depth Resource.Event.quantumDuration (chosen.2.2.record original outcome).2)
  have allocated : property (Transport.id ctx) rfl
      (program layout wide physical sameWires modulus offset)
      (actual layout wide physical sameWires modulus offset environment) := by
    unfold program actual recordedWithCells withCellsWithQuantumWires
    apply recorded_property property
    · intro inner transport same key shape fresh code chosen child original outcome reads
      exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
        (transport.workspaceTransport_readsAs_pushWorkspace key shape fresh reads)
    · intro inner cells distinct transport fresh same extension original outcome reads
      dsimp only [innerActual, RecordedInstrument.pack, Instrument.recorded,
        Instrument.embedIdentity, rowInstrument, continuation, body,
        Circuit.eventTrace, Circuit.depth, Circuit.eventDepth]
      have modulusRead : storedWord (transport.liftInput modulus) original.1 =
          storedWord modulus before := by unfold storedWord; rw [reads modulus]
      have offsetRead : storedWord (transport.liftInput offset) original.1 =
          storedWord offset before := by unfold storedWord; rw [reads offset]
      have resource := localCode_quantumResources (services := services) layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
        (bank cells distinct) (separated cells distinct transport fresh modulus offset)
        environment.quantum original.1 outcome
      simpa only [modulusRead, offsetRead, Circuit.depth] using resource
  dsimp only
  intro hidden outcome
  exact allocated (before, hidden) outcome (Transport.workspaceTransport_readsAs_id before)

private lemma ordered_count (backward : Bool)
    (first second : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx false) (a b : Nat)
    (firstBound : ∀ path, (first.eventTrace path).length ≤ a)
    (secondBound : ∀ path, (second.eventTrace path).length ≤ b) :
    ∀ path, ((Carry.orderedCode backward first second).eventTrace path).length ≤ a + b := by
  cases backward with
  | false =>
      intro path
      change List.length (_ ++ _) ≤ _
      rw [List.length_append]
      exact Nat.add_le_add (firstBound path.1) (secondBound path.2)
  | true =>
      intro path
      change List.length (_ ++ _) ≤ _
      rw [List.length_append]
      have first := firstBound path.2
      have second := secondBound path.1
      omega

private lemma carry_row_count (backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (index : Fin width)
    (whenTrue whenFalse : List (EncodedBit.GateSpec encoding)) (amount : Nat)
    (trueBound : whenTrue.length ≤ amount) (falseBound : whenFalse.length ≤ amount) :
    ∀ path, ((Carry.row (oracles := oracles) (operations := BitWord.model) (services := services)
      backward physical sameWires source index whenTrue whenFalse).eventTrace path).length ≤
        amount :=
  Streaming.bit_count physical sameWires source index _ _ amount
    (by simpa only [Carry.orderedWord_length] using trueBound)
    (by simpa only [Carry.orderedWord_length] using falseBound)

private lemma eventCount_of_eq
    (first second : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services)
      ctx ctx false) (same : first = second) (amount : Nat)
    (bounded : ∀ path, (second.eventTrace path).length ≤ amount) :
    ∀ path, (first.eventTrace path).length ≤ amount := by
  cases same
  exact bounded

private lemma carry_count (cleanLow backward : Bool) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) :
    ∀ {length : Nat} (layout : CarryLayout encoding length) (within : length ≤ width) path,
      ((Carry.code (oracles := oracles) (operations := BitWord.model) (services := services)
        cleanLow backward physical sameWires source layout within).eventTrace path).length ≤
          9 * length := by
  intro length
  induction length with
  | zero => intro layout within path; exact Nat.zero_le 0
  | succ length ih =>
      intro layout within path
      have topBound := carry_row_count (oracles := oracles) (services := services)
        backward physical sameWires source (Carry.position within)
        (Carry.top layout true) (Carry.top layout false) 1
        (by change 1 ≤ 1; omega) (by change 0 ≤ 1; omega)
      by_cases positive : 0 < length
      · have descendingBound := carry_row_count (oracles := oracles) (services := services)
          backward physical sameWires source (Carry.position within)
          (Carry.descending layout true positive) (Carry.descending layout false positive) 3
          (by change 3 ≤ 3; omega) (by change 1 ≤ 3; omega)
        have ascendingBound := carry_row_count (oracles := oracles) (services := services)
          backward physical sameWires source (Carry.position within)
          (Carry.ascending layout true positive) (Carry.ascending layout false positive) 5
          (by change 5 ≤ 5; omega) (by change 1 ≤ 5; omega)
        let first := if cleanLow && decide (length ≤ 1) then
          Circuit.id (model := .quantum AlgorithmGate.model oracles BitWord.model services)
            (allowAllocation := false) ctx else
          Carry.row backward physical sameWires source (Carry.position within)
            (Carry.descending layout true positive) (Carry.descending layout false positive)
        have firstBound : ∀ selected, (first.eventTrace selected).length ≤ 3 := by
          unfold first
          by_cases omitted : (cleanLow && decide (length ≤ 1)) = true
          · rw [ite_eq_left omitted]
            intro selected
            exact Nat.zero_le 3
          · rw [ite_eq_right omitted]
            exact descendingBound
        have combined := ordered_count backward first _ 3 (9 * length + (1 + 5)) firstBound
          (ordered_count backward _ _ (9 * length) (1 + 5) (ih layout.lower (by omega))
            (ordered_count backward _ _ 1 5 topBound ascendingBound))
        have sameCode : Carry.code (oracles := oracles) (operations := BitWord.model)
            (services := services) cleanLow backward physical sameWires source layout within =
            Carry.orderedCode backward first
              (Carry.orderedCode backward
                (Carry.code cleanLow backward physical sameWires source layout.lower (by omega))
                (Carry.orderedCode backward
                  (Carry.row backward physical sameWires source (Carry.position within)
                    (Carry.top layout true) (Carry.top layout false))
                  (Carry.row backward physical sameWires source (Carry.position within)
                    (Carry.ascending layout true positive)
                    (Carry.ascending layout false positive)))) := by
          rw [Carry.code.eq_def]
          simp only [dite_eq_left positive]
          rfl
        exact eventCount_of_eq _ _ sameCode (9 * (length + 1))
          (fun selected => (combined selected).trans (by omega)) path
      · have lowBound := carry_row_count (oracles := oracles) (services := services)
          backward physical sameWires source ⟨0, by omega⟩
          (Carry.low layout true) (Carry.low layout false) 3
          (by simp [Carry.low, show 0 < length + 1 by omega])
          (by simp [Carry.low, show 0 < length + 1 by omega])
        have sameCode : Carry.code (oracles := oracles) (operations := BitWord.model)
            (services := services) cleanLow backward physical sameWires source layout within =
            Carry.orderedCode backward
              (Carry.row backward physical sameWires source (Carry.position within)
                (Carry.top layout true) (Carry.top layout false))
              (Carry.row backward physical sameWires source ⟨0, by omega⟩
                (Carry.low layout true) (Carry.low layout false)) := by
          rw [Carry.code.eq_def]
          simp only [dite_eq_right positive]
        exact eventCount_of_eq _ _ sameCode (9 * (length + 1))
          (fun selected => (ordered_count backward _ _ 1 3 topBound lowBound selected).trans
            (by omega)) path

private lemma phase_count (layout : Layout encoding width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2)) :
    ∀ path, ((Tail.phaseCode (oracles := oracles) (operations := BitWord.model)
      (services := services) layout physical sameWires output).eventTrace path).length ≤
        width - 2 := by
  simpa only [Tail.phaseCode, Nat.mul_one] using Circuit.forRange_eventCount_le (width - 2)
    (Tail.phaseBit layout physical sameWires output) 1 (by
      intro index path
      change ((Instruction.circuit (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output
        (.phase (layout.dirty index) index)).eventTrace path).length ≤ 1
      have trace := Instruction.phase_eventTrace (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires output (layout.dirty index) index path
      refine (congrArg List.length trace).trans_le ?_
      split
      · exact Nat.le_refl 1
      · exact Nat.zero_le 1)

private lemma tail_count (layout : Layout encoding width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (Tail.code (oracles := oracles) (operations := BitWord.model) (services := services)
      layout physical sameWires source output).Path) :
    ((Tail.code layout physical sameWires source output).eventTrace path).length ≤ 13 * width := by
  have nativeCount := Streaming.native_count (oracles := oracles) (operations := BitWord.model)
    (services := services) physical sameWires layout.complementGates
  have complement : ((native (oracles := oracles) physical sameWires
      layout.complementGates).eventTrace BitWord.model services).length = width := by
    simpa only [Layout.complementGates, List.length_ofFn] using nativeCount
  have first := phase_count (oracles := oracles) (services := services)
    layout physical sameWires output path.2.1
  have carry := carry_count (oracles := oracles) (services := services) false false
    physical sameWires source layout.carryLayout (Nat.sub_le width 2) path.2.2.1
  have last := phase_count (oracles := oracles) (services := services)
    layout physical sameWires output path.2.2.2.1
  change List.length (_ ++ (_ ++ (_ ++ (_ ++ _)))) ≤ _
  simp only [List.length_append, Circuit.eventTrace, complement]
  omega

private lemma adder_count (layout : Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width))
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (Adder.wideCode (oracles := oracles) (operations := BitWord.model)
      (services := services) layout wide physical sameWires source output).Path) :
    ((Adder.wideCode layout wide physical sameWires source output).eventTrace path).length ≤
      26 * width := by
  have first := Streaming.code_eventCount layout wide physical sameWires source output path.1
  have last := tail_count layout physical sameWires source output path.2
  change List.length (_ ++ _) ≤ _
  rw [List.length_append]
  omega

private lemma comparison_count (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (source : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (path : (Comparison.complete (oracles := oracles) (services := services)
      layout wide physical sameWires source scratch.negative scratch.isZero).Path) :
    (Circuit.eventTrace
      (Comparison.complete layout wide physical sameWires source scratch.negative scratch.isZero)
      path).length ≤ 18 * width := by
  have prepared := Comparison.prepare_events_literal (oracles := oracles) (services := services)
    source scratch.negative scratch.isZero path.1
  change List.length (_ ++ _) ≤ _
  rw [List.length_append, prepared]
  cases selected : path.2 with
  | inl empty => change 3 + 0 ≤ _; omega
  | inr running =>
      have first := carry_count (oracles := oracles) (services := services) true false
        physical sameWires (Comparison.preparedRead scratch.negative)
        (layout.comparisonLayout wide) le_rfl running.2.1
      have last := carry_count (oracles := oracles) (services := services) true true
        physical sameWires (Comparison.preparedRead scratch.negative)
        (layout.comparisonLowerLayout wide)
        (by omega) running.2.2.1
      have restore := Streaming.native_count (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires layout.activePairGates
      have flag := Streaming.native_count (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires (Comparison.flagGates layout)
      change 3 + List.length (_ ++ (_ ++ (_ ++ (_ ++ _)))) ≤ _
      simp only [List.length_append, Circuit.eventTrace, restore, flag]
      change 3 + (1 + (_ + (_ + (1 + 1)))) ≤ _
      omega

/-- A separate full-path envelope charges every arm, including inconsistent or zero-Kraus paths.
This conservative total-event allowance does not replace the original coordinate-wise budgets.
-/
lemma code_allPath_eventCount (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (output : Fin (width - 2) → CWriteRef ctx (.finite 2))
    (path : (Reduction.code (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset scratch output).Path) :
    ((Reduction.code layout wide physical sameWires modulus offset scratch output).eventTrace
      path).length ≤ 88 * width + 10 := by
  have tested := test_events (oracles := oracles) (services := services)
    modulus offset scratch path.1
  change List.length (_ ++ _) ≤ _
  rw [List.length_append, tested]
  cases selected : path.2 with
  | inl empty => change 2 + 0 ≤ _; omega
  | inr running =>
      have first := comparison_count layout wide physical sameWires scratch.thresholdRead
        scratch running.2.1
      have addFirst := adder_count layout.adderLayout wide physical sameWires offset output
        running.2.2.1
      have addLast := adder_count layout.adderLayout wide physical sameWires scratch.negativeRead
        output running.2.2.2.2.1
      have last := comparison_count layout wide physical sameWires offset scratch
        running.2.2.2.2.2
      have paid := Native.leaf_eventTrace
        (model := .quantum AlgorithmGate.model oracles BitWord.model services)
        (allowAllocation := false) (differenceOp modulus offset scratch) running.1
      have toggle := Streaming.native_count (oracles := oracles) (operations := BitWord.model)
        (services := services) physical sameWires layout.toggleFlagGates
      change 2 + List.length (_ ++ (_ ++ (_ ++ (_ ++ (_ ++ _))))) ≤ _
      simp only [List.length_append, Circuit.eventTrace, paid, toggle]
      change 2 + (1 + (_ + (_ + (1 + (_ + _))))) ≤ _
      omega

/-- Lexical cells and embedding add no events; every full outer Path keeps the all-arm envelope. -/
lemma program_allPath_eventCount (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    ((program layout wide physical sameWires modulus offset).eventTrace path).length ≤
      88 * width + 10 := by
  unfold program withCellsWithQuantumWires at path ⊢
  have bound := withCellsWithQuantumWiresFrom_property
    (model := .quantum AlgorithmGate.model oracles BitWord.model services)
    (Transport.id ctx) rfl (shapes width)
    (continuation layout wide physical sameWires modulus offset)
    (fun _ _ code => ∀ selected, (code.eventTrace selected).length ≤ 88 * width + 10)
    (by
      intro inner transport same key shape fresh code available selected
      simpa only [Circuit.eventTrace] using available selected) (by
      intro inner cells distinct transport fresh same extension selected
      dsimp only [continuation, body, Circuit.eventTrace] at selected ⊢
      exact code_allPath_eventCount layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
        (bank cells distinct).output selected)
  exact bound path

/-- The same independent full-Path envelope also bounds actual quantum critical-path time.
It retains unselected zero-Kraus paths and is separate from selected-row exact correspondence.
-/
lemma program_allPath_quantumDepth (layout : Measured.Reduction.Layout encoding width)
    (wide : 2 ≤ width) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (path : (program (oracles := oracles) (services := services)
      layout wide physical sameWires modulus offset).Path) :
    (program layout wide physical sameWires modulus offset).depth
      Resource.Event.quantumDuration path ≤ 88 * width + 10 := by
  let code := program (oracles := oracles) (services := services)
    layout wide physical sameWires modulus offset
  have weighted := Circuit.depth_le_weightedCount_of_pool_le code (fun _ => 1) _ path le_rfl
  have counted : code.depth (fun _ => 1) path ≤ (code.eventTrace path).length := by
    simpa [Circuit.resourcePool, ResourcePool.weightedCount_ofList] using weighted
  exact (DepthExpr.depthEval_mono Resource.Event.quantumDuration_le_one _).trans
    (counted.trans (program_allPath_eventCount layout wide physical sameWires modulus offset path))

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope
