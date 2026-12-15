/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Record.Execution
import all QuantumAlg.Primitives.MeasuredUncompute.Recompute.Hybrid.Native

/-!
# Actual complete records of the fixed sparse call

Every native path and every paid mask-copy/clear path comes from the existing
fixed programs. The actual shared call composes these children with its full
owned numerator reset on arbitrary subnormalized inputs, preserving hidden
service state, chronological history and external Reference. Numerical field
correctness and resource bounds are separate statements about this same code.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse

namespace Parameters

noncomputable section

open Execution EncodedBit
open MeasuredUncompute.Recompute

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- The actual fixed native instruction retains Store and records its literal Unit path. -/
def nativeRecord (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) :
    Store ctx → Store ctx × (physical.native (services := services) program).Path :=
  Hybrid.nativeRecord (services := services) (allowAllocation := false)
    (StoredPhase.nativeAt (encoding := Window.encoding capacity)
      (QubitLayout.canonical _) physical.sameWires program)

/-- The operator is the matrix of that very same placed native construction. -/
def nativeOperator (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : (Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register :=
  fun _ => (StoredPhase.nativeAt (encoding := Window.encoding capacity)
    (QubitLayout.canonical _) physical.sameWires program).matrix environment.quantum

lemma native_hasRecord (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (environment : (Control.model services).Environment) :
    Hybrid.HasRecord (physical.native program) (physical.nativeRecord program)
      (physical.nativeOperator program environment) environment :=
  Hybrid.native_hasRecord (services := services) (allowAllocation := false) _ environment

/-- Both real control-transfer paths enclose the actual native EEA path. -/
def controlledRecord (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) (mode : Control.Mode) :=
  Control.record capacity physical.stream physical.width physical.widthBound
    physical.frame.window mode (physical.native (services := services) program)
    (physical.nativeRecord program)

def controlledOperator (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) (mode : Control.Mode)
    (environment : (Control.model services).Environment) :=
  Control.operator capacity physical.stream physical.width physical.widthBound
    physical.frame.window mode (physical.nativeOperator program environment) environment

lemma controlled_hasRecord (program : UnitaryCircuit AlgorithmGate.model .empty
    (QubitLayout.canonical (Window.encoding capacity).width).toQuantum) (mode : Control.Mode)
    (environment : (Control.model services).Environment) :
    Hybrid.HasRecord
      (Call.controlled physical.frame physical.stream physical.width physical.widthBound mode
        (physical.native program))
      (physical.controlledRecord program mode)
      (physical.controlledOperator program mode environment) environment :=
  Control.code_hasRecord capacity physical.stream physical.width physical.widthBound
    physical.frame.window mode (physical.native program) (physical.nativeRecord program)
    (physical.nativeOperator program environment) environment
    (physical.native_hasRecord program environment)

/-- These are the complete paths of both fixed arithmetic stages and both paid mask schedules. -/
def phaseRecord (kind : Kind) : Store ctx → Store ctx ×
    (Call.phase physical.frame (physical.children (services := services)) kind).Path :=
  Hybrid.record physical.frame.physical physical.frame.sameWires
    (physical.frame.words .numerator) (physical.frame.selector kind)
    (physical.frame.words .work1) (physical.frame.selectorSaved kind)
    (.storage physical.results.mask.toCStorageRef) physical.scratch
    (physical.children.phaseForward kind) (physical.children.phaseReverse kind)
    (physical.nativeRecord (physical.phaseProgram kind))
    (physical.nativeRecord (physical.phaseReverseProgram kind))

def phaseOperator (kind : Kind) (environment : (Control.model services).Environment) :=
  Hybrid.operator physical.frame.physical physical.frame.sameWires
    (physical.frame.words .numerator) (physical.frame.selector kind)
    (physical.frame.words .work1) (physical.frame.selectorSaved kind)
    (.storage physical.results.mask.toCStorageRef) physical.scratch
    (physical.children.phaseForward kind) (physical.children.phaseReverse kind)
    (physical.nativeRecord (physical.phaseProgram kind))
    (physical.nativeRecord (physical.phaseReverseProgram kind))
    (physical.nativeOperator (physical.phaseProgram kind) environment)
    (physical.nativeOperator (physical.phaseReverseProgram kind) environment) environment

/-- The same stored full mask supplies both actual feedback schedules. -/
lemma phase_hasRecord (kind : Kind)
    (separate : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (environment : (Control.model services).Environment) :
    Hybrid.HasRecord (Call.phase physical.frame physical.children kind)
      (physical.phaseRecord kind) (physical.phaseOperator kind environment) environment :=
  Hybrid.code_hasRecord physical.frame.physical physical.frame.sameWires
    (physical.frame.words .numerator) (physical.frame.selector kind)
    (physical.frame.words .work1) (physical.frame.selectorSaved kind)
    (.storage physical.results.mask.toCStorageRef) physical.scratch
    (physical.children.phaseForward kind) (physical.children.phaseReverse kind)
    (physical.nativeRecord (physical.phaseProgram kind))
    (physical.nativeRecord (physical.phaseReverseProgram kind))
    (physical.nativeOperator (physical.phaseProgram kind) environment)
    (physical.nativeOperator (physical.phaseReverseProgram kind) environment) environment separate
    (physical.native_hasRecord (physical.phaseProgram kind) environment)
    (physical.native_hasRecord (physical.phaseReverseProgram kind) environment)

/-- Paid feedback changes no original structural input outside its actual scratch cell. -/
lemma phaseRecord_read (kind : Kind) (store : Store ctx) {shape : CShape}
    (input : CInputRef ctx shape) (separate : physical.scratch.key ∉ input.storageKeys) :
    (physical.phaseRecord (services := services) kind store).1.read input = store.read input := by
  have first := Hybrid.Mask.phaseRecord_other (services := services)
    physical.frame.physical physical.frame.sameWires (physical.frame.words .numerator)
    (.storage physical.results.mask.toCStorageRef) physical.scratch store input separate
    (allowAllocation := false)
  have last := Hybrid.Mask.negativeRecord_other (services := services)
    physical.frame.physical physical.frame.sameWires (physical.frame.selector kind)
    (physical.frame.words .work1) (physical.frame.selectorSaved kind)
    (.storage physical.results.mask.toCStorageRef) physical.scratch
    (Hybrid.Mask.phaseRecord (services := services) physical.frame.physical
      physical.frame.sameWires (physical.frame.words .numerator)
      (.storage physical.results.mask.toCStorageRef) physical.scratch store
      (allowAllocation := false)).1 input separate (allowAllocation := false)
  exact last.trans first

/-- The original three-layer swap contributes its actual Unit path and retains Store. -/
def swapRecord : Store ctx → Store ctx ×
    (Call.swap (services := services) physical.frame false).Path :=
  Hybrid.nativeRecord (services := services) (allowAllocation := false)
    (Control.placed capacity physical.frame.window (Swap.windowProgram capacity))

def swapOperator (environment : (Control.model services).Environment) :
    Store ctx → UnitaryOperator ctx.register := fun _ =>
  (Control.placed capacity physical.frame.window (Swap.windowProgram capacity)).matrix
    environment.quantum

lemma swap_hasRecord (environment : (Control.model services).Environment) :
    Hybrid.HasRecord (Call.swap physical.frame false) physical.swapRecord
      (physical.swapOperator environment) environment :=
  Hybrid.native_hasRecord (services := services) (allowAllocation := false) _ environment

/-- Complete actual prefix record, retaining the Store passed from EEA to sparse save. -/
def beforeRecord (kind : Kind) :=
  Call.Record.before physical.frame (physical.children (services := services))
    physical.stream physical.width physical.widthBound
    (physical.controlledRecord physical.normalProgram .temporary)
    (fun selected => physical.nativeRecord (physical.saveProgram selected)) kind

/-- Complete actual suffix record with fresh backward and both full-mask schedules. -/
def tailRecord (kind : Kind) :=
  Call.Record.tail physical.frame (physical.children (services := services))
    physical.stream physical.width physical.widthBound
    (physical.controlledRecord physical.forwardProgram .normal)
    (physical.controlledRecord physical.backwardProgram)
    physical.phaseRecord physical.swapRecord kind

def beforeOperator (kind : Kind) (environment : (Control.model services).Environment) :=
  Call.Record.beforeOperator physical.frame (physical.children (services := services))
    physical.stream physical.width
    physical.widthBound (physical.controlledRecord physical.normalProgram .temporary)
    (physical.controlledOperator physical.normalProgram .temporary environment)
    (fun selected => physical.nativeOperator (physical.saveProgram selected) environment) kind

def tailOperator (kind : Kind) (environment : (Control.model services).Environment) :=
  Call.Record.tailOperator physical.frame (physical.children (services := services))
    physical.stream physical.width
    physical.widthBound (physical.controlledRecord physical.forwardProgram .normal)
    (physical.controlledRecord physical.backwardProgram) physical.phaseRecord
    (physical.controlledOperator physical.forwardProgram .normal environment)
    (fun mode => physical.controlledOperator physical.backwardProgram mode environment)
    (physical.phaseOperator · environment) (physical.swapOperator environment) kind

/-- A statement about the actual code and concrete records, with no supplied action certificate. -/
def stageEquation (kind : Kind) (environment : (Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) : Prop :=
  Call.Record.ExecutesStageRecords physical.frame physical.children physical.stream
    physical.width physical.widthBound
    (physical.controlledRecord physical.normalProgram .temporary)
    (physical.controlledRecord physical.forwardProgram .normal)
    (physical.controlledRecord physical.backwardProgram)
    (fun selected => physical.nativeRecord (physical.saveProgram selected))
    physical.phaseRecord physical.swapRecord
    (physical.controlledOperator physical.normalProgram .temporary environment)
    (physical.controlledOperator physical.forwardProgram .normal environment)
    (fun mode => physical.controlledOperator physical.backwardProgram mode environment)
    (fun selected => physical.nativeOperator (physical.saveProgram selected) environment)
    (physical.phaseOperator · environment) (physical.swapOperator environment)
    environment kind Reference state

/-- Arbitrary complete inputs execute the concrete sparse stages around the original full reset. -/
lemma code_execute_records {shape : CShape} (input : CInputRef ctx shape)
    (outputsFree : ∀ index, (physical.results.output index).key ∉ input.storageKeys)
    (maskFree : physical.results.mask.key ∉ input.storageKeys)
    (scratchInput : physical.scratch.key ∉ input.storageKeys)
    (scratchMask : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (kind : Kind) (environment : (Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    physical.stageEquation kind environment Reference state := by
  refine Call.Record.code_execute_stage_records physical.frame physical.children
    physical.stream physical.width physical.widthBound
    (physical.controlledRecord physical.normalProgram .temporary)
    (physical.controlledRecord physical.forwardProgram .normal)
    (physical.controlledRecord physical.backwardProgram)
    (fun selected => physical.nativeRecord (physical.saveProgram selected))
    physical.phaseRecord physical.swapRecord input outputsFree maskFree
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun selected store => physical.phaseRecord_read selected store input scratchInput)
    (physical.controlledOperator physical.normalProgram .temporary environment)
    (physical.controlledOperator physical.forwardProgram .normal environment)
    (fun mode => physical.controlledOperator physical.backwardProgram mode environment)
    (fun selected => physical.nativeOperator (physical.saveProgram selected) environment)
    (physical.phaseOperator · environment) (physical.swapOperator environment)
    (fun _ => True) environment ?_ ?_ ?_ ?_ ?_ ?_ kind Reference state ?_
  · intro reference history historyFinite initial _
    exact physical.controlled_hasRecord physical.normalProgram .temporary environment
      reference initial
  · intro reference history historyFinite initial _
    exact physical.controlled_hasRecord physical.forwardProgram .normal environment
      reference initial
  · intro mode reference history historyFinite initial _
    exact physical.controlled_hasRecord physical.backwardProgram mode environment reference initial
  · intro selected reference history historyFinite initial _
    exact physical.native_hasRecord (physical.saveProgram selected) environment reference initial
  · intro selected reference history historyFinite initial _
    exact physical.phase_hasRecord selected scratchMask environment reference initial
  · intro reference history historyFinite initial _
    exact physical.swap_hasRecord environment reference initial
  · intro _ _
    trivial

/-- No extra caller input is required for the unconditional complete CQ execution equation. -/
lemma code_execute
    (scratchMask : physical.scratch.key ∉
      (CInputRef.storage physical.results.mask.toCStorageRef).storageKeys)
    (kind : Kind) (environment : (Control.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    physical.stageEquation kind environment Reference state := by
  let empty : CInputRef ctx (.fixedVector 0 .bit) := .fixedVector Fin.elim0
  have keys : empty.storageKeys = [] := rfl
  exact physical.code_execute_records empty
    (by intro index; rw [keys]; simp) (by rw [keys]; simp)
    (by rw [keys]; simp) scratchMask kind environment Reference state

end

end Parameters

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
