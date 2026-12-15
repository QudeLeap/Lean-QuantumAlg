/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Factory.Prepared.Tables.Support
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Outer.Frame.Retained

/-!
# Original reads across the actual five-array construction

The builder updates its five arrays and four persistent working words. Reads
outside those exact outputs retain their values from the same positive source
block. In particular the original input and sampled offset precede every table
allocation, so their separation follows from actual storage freshness.
-/

namespace QuantumAlg

open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve

noncomputable section

/-- Generic allocation framing is proved before the five concrete context indices are inserted. -/
private lemma allocated_table_output_free {outer inner : RuntimeCtx .quantum}
    {width length rowCount : Nat} (frame : WindowTables.Outer.Frame outer width rowCount)
    (lift : Transport outer inner)
    (cells : Cells inner (WindowTables.Outer.tableShapes width length))
    (distinct : cells.Distinct) (separated : cells.TransportSeparated lift)
    (row : Fin rowCount) {shape : CShape} (observed : CInputRef outer shape)
    (free : ∀ key ∈ [frame.product.key, frame.inverse.key, frame.temporary.key, frame.slope.key],
      key ∉ observed.storageKeys) :
    ∀ key ∈ (frame.tableFrame lift cells distinct separated row).outputKeys,
      key ∉ (lift.liftInput observed).storageKeys := by
  intro key written
  have outputs : key ∈
      [(WindowTables.Outer.arraysOfCells cells distinct).x.key,
        (WindowTables.Outer.arraysOfCells cells distinct).y.key,
        (WindowTables.Outer.arraysOfCells cells distinct).c.key,
        (WindowTables.Outer.arraysOfCells cells distinct).d.key,
        (WindowTables.Outer.arraysOfCells cells distinct).e.key] ++
      [frame.product.key, frame.inverse.key, frame.temporary.key, frame.slope.key] := by
    simpa only [WindowTables.TableFrame.outputKeys,
      WindowTables.Outer.Frame.tableFrame, WindowTables.Outer.Frame.transport,
      WindowTables.Outer.Frame.work, Transport.liftWrite_key,
      List.cons_append, List.nil_append] using written
  rcases List.mem_append.mp outputs with fresh | persistent
  · rw [WindowTables.Outer.arraysOfCells_keys] at fresh
    exact Cells.workspaceCells_transportSeparated_avoids_of_mem
      cells lift separated fresh observed
  · rw [Transport.liftInput_storageKeys]
    exact free key persistent

/-- Transport retains the ten literal persistent storage identities. -/
private lemma transported_keyAt {outer inner : RuntimeCtx .quantum}
    {width rowCount : Nat} (frame : WindowTables.Outer.Frame outer width rowCount)
    (lift : Transport outer inner) (index : Fin 10) :
    (frame.transport lift).keyAt index = frame.keyAt index := by
  fin_cases index <;>
    simp only [WindowTables.Outer.Frame.keyAt, WindowTables.Outer.Frame.transport,
      Transport.liftWrite_key]

end
end QuantumAlg

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables

open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve

noncomputable section

namespace Five

variable {outer : RuntimeCtx .quantum} {width window rowCount : Nat}
  (frame : WindowTables.Outer.Frame outer width rowCount)

/-- Exactly the four persistent working words need caller-side separation. -/
def WorkFree {shape : CShape} (observed : CInputRef outer shape) : Prop :=
  ∀ key ∈ [frame.product.key, frame.inverse.key, frame.temporary.key, frame.slope.key],
    key ∉ observed.storageKeys

/-- Storage transport preserves separation from the same four actual output identities. -/
lemma transport_work_free {inner : RuntimeCtx .quantum} (lift : Transport outer inner)
    {shape : CShape} (observed : CInputRef outer shape) (free : WorkFree frame observed) :
    WorkFree (frame.transport lift) (lift.liftInput observed) := by
  simpa only [WorkFree, WindowTables.Outer.Frame.transport,
    Transport.liftWrite_key, Transport.liftInput_storageKeys] using free

/-- The four scalar outputs are the first four literal indices of a typed persistent frame. -/
private lemma work_free_of_keyAt {shape : CShape} (observed : CInputRef outer shape)
    (free : ∀ index : Fin 10, frame.keyAt index ∉ observed.storageKeys) :
    WorkFree frame observed := by
  intro key member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact free 0
  · exact free 1
  · exact free 2
  · exact free 3

/-- Every caller read precedes all four retained working cells of the actual allocator. -/
lemma retained_work_free (ctx : RuntimeCtx .quantum) (width baseCount : Nat)
    {shape : CShape} (observed : CInputRef ctx shape) :
    WorkFree (WindowTables.Outer.Preparation.Signed.retainedFrame ctx width baseCount)
      ((RetainedCells.transport ctx
        (WindowTables.Outer.sharedShapes width (2 * (baseCount + 1)))).liftInput observed) := by
  apply work_free_of_keyAt
  intro index
  exact WindowTables.Outer.Frame.retained_key_avoids_original
    ctx width (rowCount := 2 * (baseCount + 1)) observed index

/-- Fresh arrays and the original four-word separation protect the actual lifted read. -/
lemma frameAt_output_free (row : Fin rowCount) {shape : CShape}
    (observed : CInputRef outer shape) (free : WorkFree frame observed) :
    ∀ key ∈ (frameAt (window := window) frame row).outputKeys,
      key ∉ ((transport5 outer width window).liftInput observed).storageKeys := by
  exact allocated_table_output_free frame (transport5 outer width window)
    (package5 outer width window).cells (package5 outer width window).distinct
    (package5 outer width window).separated row observed free

variable {services : ClassicalOracleModel}

end Five
end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace QuantumAlg
open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
open EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank.Factory.Prepared.Tables
open Five
noncomputable section
variable {outer : RuntimeCtx .quantum} {width window rowCount : Nat}
  (frame : WindowTables.Outer.Frame outer width rowCount) {services : ClassicalOracleModel}

/-- Actual construction retains a protected read from the same positive pre-allocation block. -/
private lemma constructed_read_source (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (row : Fin rowCount) (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    {shape : CShape} (observed : CInputRef outer shape) (free : WorkFree frame observed)
    (returned)
    (positive : 0 < ((entryState (window := window) frame row
      environment Reference state).block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      returned.1.read ((transport5 outer width window).liftInput observed) =
        original.1.read observed := by
  obtain ⟨pushed, live, read⟩ :=
    (frameAt (window := window) frame row).runtimeCircuit_supported_read
      (model := EncodedBit.StoredWordInput.model services) spec
      environment Reference (pushState Reference state)
      ((transport5 outer width window).liftInput observed)
      (frameAt_output_free frame row observed free) returned positive
  obtain ⟨original, supported, reads⟩ :=
    pushState_supported_reads outer width window Reference state pushed live
  exact ⟨original, supported, read.trans (reads observed)⟩

end
end QuantumAlg

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
namespace Factory.Prepared.Tables
open Execution ClassicalWorkspace ClassicalRoutines.EllipticCurve
noncomputable section
namespace Five
variable {outer : RuntimeCtx .quantum} {width window rowCount : Nat}
  (frame : WindowTables.Outer.Frame outer width rowCount) {services : ClassicalOracleModel}

/-- Actual construction retains a protected read from the same positive pre-allocation block. -/
lemma entryState_supported_read (spec : ClassicalAlgorithms.Modular.ModulusSpec width)
    (row : Fin rowCount) (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History))
    {shape : CShape} (observed : CInputRef outer shape) (free : WorkFree frame observed)
    (returned)
    (positive : 0 < ((entryState (window := window) frame row
      environment Reference state).block returned).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      returned.1.read ((transport5 outer width window).liftInput observed) =
        original.1.read observed :=
  constructed_read_source frame spec row environment Reference state observed free returned positive

end Five

variable (base : RuntimeCtx .quantum) (w capacity baseCount : Nat)
  (empty : base.quantumWires = [])

/-- The actual retained offset exists before any of the original ten table cells. -/
abbrev originalCtx := OffsetPoint.Runtime.resultCtx (SmallOrder.Prefix.post base capacity) w

/-- Every reference before table allocation has one structural lift into the seeded scratch. -/
def originalRead {shape : CShape}
    (observed : CInputRef (originalCtx base w capacity) shape) :
    CInputRef (Seed.scratchCtx base w capacity baseCount empty) shape :=
  (scratchTransport base w capacity baseCount empty).liftInput
    ((transport base w capacity baseCount empty).liftInput
      ((RetainedCells.transport (originalCtx base w capacity)
        (WindowTables.Outer.sharedShapes w (2 * (baseCount + 1)))).liftInput observed))

/-- Actual retained freshness separates all original reads from the persistent work words. -/
lemma originalRead_work_free {shape : CShape}
    (observed : CInputRef (originalCtx base w capacity) shape) :
    Five.WorkFree (scratchFrame base w capacity baseCount empty)
      (originalRead base w capacity baseCount empty observed) := by
  exact Five.transport_work_free _ (scratchTransport base w capacity baseCount empty) _
    (Five.transport_work_free _ (transport base w capacity baseCount empty) _
      (Five.retained_work_free (originalCtx base w capacity) w baseCount observed))

/-- Original caller cells retain their values across the real nine-output builder. -/
lemma entryState_original_read (services : ClassicalOracleModel)
    (input : CInputRef base (Input.shape w capacity))
    (spec : ClassicalAlgorithms.Modular.ModulusSpec w)
    (window : Nat) (row : Fin (2 * (baseCount + 1)))
    (environment : (EncodedBit.StoredWordInput.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    {shape : CShape} (observed : CInputRef (originalCtx base w capacity) shape)
    (returned)
    (positive : 0 < ((entryState base w capacity baseCount empty services input window row
      environment Reference state).block returned).mass) :
    ∃ original,
      0 < ((Seed.entryState base w capacity baseCount empty services input
        environment Reference state).block original).mass ∧
      returned.1.read ((Five.transport5 (Seed.scratchCtx base w capacity baseCount empty)
        w window).liftInput (originalRead base w capacity baseCount empty observed)) =
          original.1.read (originalRead base w capacity baseCount empty observed) := by
  exact Five.entryState_supported_read (scratchFrame base w capacity baseCount empty)
    spec row environment Reference
    (Seed.entryState base w capacity baseCount empty services input environment Reference state)
    (originalRead base w capacity baseCount empty observed)
    (originalRead_work_free base w capacity baseCount empty observed) returned positive

end
end Factory.Prepared.Tables
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
