/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope.Execution
import all QuantumAlg.Core.Execution.Instrument.Allocation.Read
import all QuantumAlg.Core.Execution.Classical.Workspace.Transport.Store

/-!
# Every original cell survives the actual modular row and lexical release

The child record is the exact previously proved row record. Fresh allocation
supplies every needed exclusion from original structural reads, and the
existing retained-instrument allocator transports those equalities through
its literal push/pop spine. The final Store is the original complete Store.
-/

namespace QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope

noncomputable section

open Execution ClassicalWorkspace Instrument
open scoped BigOperators

variable {Data : Type} {encoding : BinaryLabelEncoding Data} {width : Nat}
  {oracles : OracleModel} {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}

/-- Proof-only induction follows the existing packed constructor and its actual workspace child. -/
private lemma recorded_property {gates : GateModel} {operations : ClassicalOpModel}
    {environment : (ExecutionModel.quantum gates oracles operations services).Environment}
    {outer : RuntimeCtx .quantum}
    (property : ∀ {inner : RuntimeCtx .quantum}, Transport outer inner →
      outer.quantumWires = inner.quantumWires →
      (code : Circuit (.quantum gates oracles operations services) inner inner true) →
      RecordedInstrument.Packed code environment → Prop)
    (workspace : ∀ {inner : RuntimeCtx .quantum} (transport : Transport outer inner)
      (same : outer.quantumWires = inner.quantumWires) (key : StorageKey) (shape : CShape)
      (fresh : key ∉ inner.keys)
      (code : Circuit (.quantum gates oracles operations services)
        (inner.addWorkspace key shape fresh) (inner.addWorkspace key shape fresh) true)
      (chosen : RecordedInstrument.Packed code environment),
      property (transport.underWorkspace key shape fresh)
        (quantumWires_same_underWorkspace same key shape fresh) code chosen →
      property transport same (Circuit.workspace
        (model := .quantum gates oracles operations services) inner key shape fresh code)
        (packedWorkspace key shape fresh chosen))
    (transport : Transport outer ctx) (same : outer.quantumWires = ctx.quantumWires)
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes), cells.Distinct →
      (innerTransport : Transport outer inner) → cells.TransportSeparated innerTransport →
      outer.quantumWires = inner.quantumWires → WorkspacePrefix ctx inner →
      Circuit (.quantum gates oracles operations services) inner inner true)
    (chosen : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      RecordedInstrument.Packed (body cells distinct innerTransport separated innerSame extension)
        environment)
    (child : ∀ {inner : RuntimeCtx .quantum} (cells : Cells inner shapes)
      (distinct : cells.Distinct) (innerTransport : Transport outer inner)
      (separated : cells.TransportSeparated innerTransport)
      (innerSame : outer.quantumWires = inner.quantumWires) (extension : WorkspacePrefix ctx inner),
      property innerTransport innerSame (body cells distinct innerTransport separated innerSame
        extension) (chosen cells distinct innerTransport separated innerSame extension)) :
    property transport same (withCellsWithQuantumWiresFrom transport same shapes body)
      (recordedWithCellsFrom transport same shapes body chosen) := by
  induction shapes generalizing ctx with
  | nil => exact child _ _ _ _ _ (WorkspacePrefix.refl ctx)
  | cons shape shapes inductionHypothesis =>
      dsimp only [recordedWithCellsFrom, withCellsWithQuantumWiresFrom]
      apply inductionHypothesis
      intro inner cells distinct innerTransport separated innerSame extension
      apply workspace
      exact child _ _ _ _ _
        (extension.underWorkspace inner.canonicalFreshKey shape inner.canonicalFreshKey_fresh)

/-- Both outcome overwrites and all paid scratch writes preserve every original caller read. -/
lemma innerActual_read (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment)
    {inner : RuntimeCtx .quantum} (cells : Cells inner (shapes width))
    (distinct : cells.Distinct) (transport : Transport ctx inner)
    (fresh : cells.TransportSeparated transport) (same : ctx.quantumWires = inner.quantumWires)
    {shape : CShape} (observed : CInputRef ctx shape) :
    let chosen := innerActual layout wide physical sameWires modulus offset environment
      cells distinct transport fresh same
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      (chosen.2.2.record original outcome).1.1.read (transport.liftInput observed) =
        original.1.read (transport.liftInput observed) := by
  dsimp only
  have scratchSafe :
      (scratch cells).threshold.key ∉ (transport.liftInput observed).storageKeys ∧
      (scratch cells).negative.key ∉ (transport.liftInput observed).storageKeys ∧
      (scratch cells).isZero.key ∉ (transport.liftInput observed).storageKeys := by
    cases cells with
    | cons threshold rest =>
        cases rest with
        | cons negative rest =>
            cases rest with
            | cons flag records =>
                exact ⟨fresh.1 observed, fresh.2.1 observed, fresh.2.2.1 observed⟩
  intro original outcome
  exact codeRecord_read layout wide physical
    (sameWires.trans (quantumLayout_wires_of_quantumWires same))
    (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
    (bank cells distinct).output (transport.liftInput observed)
    scratchSafe.1 scratchSafe.2.1 scratchSafe.2.2
    (bank_avoids cells distinct transport fresh observed) original.1 outcome

/-- The same original structural read survives all real lexical releases and both measurements. -/
lemma actual_read (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) {shape : CShape} (observed : CInputRef ctx shape) :
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome,
      (chosen.2.2.record original outcome).1.1.read observed = original.1.read observed := by
  unfold actual
  apply recordedWithCells_read
  intro inner cells distinct transport fresh same extension
  exact innerActual_read layout wide physical sameWires modulus offset environment
    cells distinct transport fresh same observed

/-- Releasing actual scratch and record cells restores the whole original Store, not only inputs.
-/
lemma actual_store (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.1 = original.1 := by
  dsimp only
  intro original outcome
  apply Store.store_eq_of_storage_reads
  intro shape observed
  exact actual_read layout wide physical sameWires modulus offset environment
    (.storage observed) original outcome

/-- The same complete retained record leaves the service hidden state unchanged. -/
lemma actual_hidden (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) :
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2 := by
  let property := fun {inner : RuntimeCtx .quantum} (_ : Transport ctx inner)
    (_ : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, (chosen.2.2.record original outcome).1.2 = original.2
  unfold actual recordedWithCells
  apply recorded_property property
  · intro inner transport same key shape fresh code chosen child original outcome
    exact child (original.1.pushWorkspace key shape fresh, original.2) outcome
  · intro inner cells distinct transport fresh same extension original outcome
    rfl

/-- The original two measured tuples have their common scalar; the true zero arm is identity. -/
def rowScalar (offset : BitVec width) : ℂ :=
  if offset = 0 then 1 else NormalizedVector.invSqrt2 ^ (2 * (width - 2))

/-- A coherent full physical label family retains its arbitrary reference in the actual context. -/
def coherentVector (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    {Reference : Register} {Index : Type} [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ) :
    HilbertVector (ctx.register.prod Reference) :=
  HilbertVector.reindex
    ((basisOfEqualWires physical.toQuantum ctx.quantumLayout sameWires).prodCongr
      (Equiv.refl Reference.Index))
    (∑ index, amplitude index •
      (NormalizedVector.ket (R := Register.prod physical.toQuantum.register Reference)
        (physical.basisEquiv.symm (encoding.encode (state index)), reference index)).vec)

/-- The original helper-clean action includes all coherent families and arbitrary references. -/
def RowAction (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : BitVec width) (operator : HilbertOperator ctx.register) : Prop :=
  ∀ (Reference : Register) (Index : Type) [Fintype Index]
    (state : Index → Data) (reference : Index → Reference.Index) (amplitude : Index → ℂ),
    (∀ index, layout.helpersClean (state index)) →
    (referenceLift Reference operator).applyVec
      (coherentVector physical sameWires state reference amplitude) =
      coherentVector physical sameWires
        (fun index => Instruction.wordLabel (layout.modularWord wide modulus offset) (state index))
        reference (fun index => amplitude index * rowScalar offset)

/-- Every retained outcome is either the literal zero operator or the original coherent action. -/
lemma localCode_action (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width)) (scratch : Scratch ctx width)
    (bank : RecordBank ctx (width - 2))
    (separate : Separated modulus offset scratch bank.output)
    (environment : oracles.Interpretation) (store : Store ctx)
    (outcomes : CodeOutcomes layout physical sameWires) :
    localCode (services := services) layout wide physical sameWires modulus offset scratch
      bank.output environment store outcomes = 0 ∨
    RowAction layout wide physical sameWires (storedWord modulus store) (storedWord offset store)
      (localCode (services := services) layout wide physical sameWires modulus offset scratch
        bank.output environment store outcomes) := by
  rcases outcomes with ⟨⟨⟩, selected⟩
  cases selected with
  | inl zero =>
      by_cases absent : storedWord offset store = 0
      · right
        intro Reference Index _ state reference amplitude clean
        simp only [localCode, ite_eq_left absent, lift_one, HilbertOperator.one_applyVec]
        simp only [absent, rowScalar, ite_true, mul_one,
          Measured.Reduction.Layout.modularWord, Instruction.wordLabel]
      · exact Or.inl (by simp only [localCode, ite_eq_right absent])
  | inr running =>
      by_cases absent : storedWord offset store = 0
      · exact Or.inl (by simp only [localCode, ite_eq_left absent])
      · right
        intro Reference Index _ state reference amplitude clean
        rw [localCode_reference layout wide physical sameWires modulus offset scratch bank.output
          separate environment Reference]
        have action := codeKraus_coherent_nonzero (services := services)
          layout wide physical sameWires modulus offset scratch bank separate environment store
          absent running state reference amplitude clean
        simpa only [coherentVector, rowScalar, ite_eq_right absent] using action

/-- Actual allocation preserves that same zero-or-action alternative at the original input words.
All structural separation is derived from the real fresh fields; no branch certificate is input.
-/
lemma actual_action (layout : Measured.Reduction.Layout encoding width) (wide : 2 ≤ width)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (modulus offset : CInputRef ctx (.unsignedWord width))
    (environment : (ExecutionModel.quantum AlgorithmGate.model oracles BitWord.model
      services).Environment) (before : Store ctx) :
    let chosen := actual layout wide physical sameWires modulus offset environment
    letI : Fintype chosen.1 := chosen.2.1
    ∀ hidden outcome, chosen.2.2.operator (before, hidden) outcome = 0 ∨
      RowAction layout wide physical sameWires
        (storedWord modulus before) (storedWord offset before)
        (chosen.2.2.operator (before, hidden) outcome) := by
  let property := fun {inner : RuntimeCtx .quantum} (transport : Transport ctx inner)
    (same : ctx.quantumWires = inner.quantumWires)
    (code : Circuit (.quantum AlgorithmGate.model oracles BitWord.model services) inner inner true)
    (chosen : RecordedInstrument.Packed code environment) =>
      letI : Fintype chosen.1 := chosen.2.1
      ∀ original outcome, transport.ReadsAs before original.1 →
        chosen.2.2.operator original outcome = 0 ∨
          RowAction layout wide physical
            (sameWires.trans (quantumLayout_wires_of_quantumWires same))
            (storedWord modulus before) (storedWord offset before)
            (chosen.2.2.operator original outcome)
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
        Instrument.embedIdentity, rowInstrument]
      have modulusRead : storedWord (transport.liftInput modulus) original.1 =
          storedWord modulus before := by unfold storedWord; rw [reads modulus]
      have offsetRead : storedWord (transport.liftInput offset) original.1 =
          storedWord offset before := by unfold storedWord; rw [reads offset]
      have action := localCode_action (services := services) layout wide physical
        (sameWires.trans (quantumLayout_wires_of_quantumWires same))
        (transport.liftInput modulus) (transport.liftInput offset) (scratch cells)
        (bank cells distinct) (separated cells distinct transport fresh modulus offset)
        environment.quantum original.1 outcome
      simpa only [modulusRead, offsetRead] using action
  dsimp only
  intro hidden outcome
  exact allocated (before, hidden) outcome (Transport.workspaceTransport_readsAs_id before)

end

end QuantumAlg.MAU.Addition.Gidney.Measured.Runtime.Reduction.Scope
