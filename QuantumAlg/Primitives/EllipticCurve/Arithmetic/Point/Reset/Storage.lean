/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum
import all QuantumAlg.Core.Execution.Classical.Workspace.Cells.Package
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Circuit
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Count
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Measured.Ledger

/-!
# Actual separately typed query and point-reset records

Query width and complete point-reset width are independent. Both records
name real writable cells. Equal-width callers can use the same original
record without allocation. The runtime allocator supplies two real packages;
its consumer receives their actual references, not converted mask values.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage

noncomputable section

open Execution ClassicalWorkspace EncodedBit.WindowLookup

/-- One real packed mask followed by its actual independent measurement outcome cells. -/
def shapes (width : Nat) : List CShape :=
  .bits width :: List.replicate width (.finite 2)

private def outcomeRef {kind : ProblemKind} {ctx : RuntimeCtx kind} :
    (width : Nat) → Cells ctx (List.replicate width (.finite 2)) →
      Fin width → CWriteRef ctx (.finite 2)
  | 0, _, index => Fin.elim0 index
  | width + 1, .cons first rest, index =>
      Fin.cases first.ref (outcomeRef width rest) index

private lemma outcomeRef_avoids {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (width : Nat) (cells : Cells ctx (List.replicate width (.finite 2)))
    (key : StorageKey) (avoids : cells.AvoidsKey key) (index : Fin width) :
    (outcomeRef width cells index).key ≠ key := by
  induction width with
  | zero => exact Fin.elim0 index
  | succ width ih =>
      cases cells with
      | cons first rest =>
          exact Fin.cases avoids.1 (fun next => ih rest avoids.2 next) index

private lemma outcomeRef_injective {kind : ProblemKind} {ctx : RuntimeCtx kind}
    (width : Nat) (cells : Cells ctx (List.replicate width (.finite 2)))
    (distinct : cells.Distinct) :
    Function.Injective (fun index => (outcomeRef width cells index).key) := by
  induction width with
  | zero => intro index; exact Fin.elim0 index
  | succ width ih =>
      cases cells with
      | cons first rest =>
          intro left right
          refine Fin.cases ?_ (fun left => ?_) left
          · refine Fin.cases (fun _ => rfl) (fun right same => ?_) right
            exact False.elim (outcomeRef_avoids width rest first.ref.key distinct.1 right same.symm)
          · refine Fin.cases (fun same => ?_) (fun right same => ?_) right
            · exact False.elim (outcomeRef_avoids width rest first.ref.key distinct.1 left same)
            · exact congrArg Fin.succ (ih rest distinct.2 same)

/-- The complete typed storage interface of one actual measurement/pack/reset circuit. -/
structure ResultFrame (ctx : RuntimeCtx .quantum) (width : Nat) where
  /-- Ordered writable destinations of the actual bit measurements. -/
  output : Fin width → CWriteRef ctx (.finite 2)
  /-- The complete packed outcome used by the actual reset correction. -/
  mask : CWriteRef ctx (.bits width)
  /-- Distinct measured bits write to distinct actual storage keys. -/
  outputDistinct : Function.Injective (fun index => (output index).key)
  /-- Outcome writes do not overwrite the packed-mask destination. -/
  outsideMask : ∀ index, (output index).key ≠ mask.key

/-- Obtain the exact mask and outcomes from one actually allocated heterogeneous package. -/
def ResultFrame.ofCells {ctx : RuntimeCtx .quantum} (width : Nat)
    (cells : Cells ctx (shapes width)) (distinct : cells.Distinct) : ResultFrame ctx width := by
  cases cells with
  | cons first rest =>
      exact { output := outcomeRef width rest
              mask := first.ref
              outputDistinct := outcomeRef_injective width rest distinct.2
              outsideMask := outcomeRef_avoids width rest first.ref.key distinct.1 }

/-- The two widths are tracked in their references, rather than identified by an assumption. -/
structure Frame (ctx : RuntimeCtx .quantum) (queryWidth resetWidth : Nat) where
  /-- The logical field-width record used by the actual table query. -/
  query : ResultFrame ctx queryWidth
  /-- The full-capacity record used by the actual point-word reset. -/
  point : ResultFrame ctx resetWidth

/-- Equal-width instances keep the original exact references and require no new allocation. -/
def Frame.shared {ctx : RuntimeCtx .quantum} {width : Nat}
    (record : ResultFrame ctx width) : Frame ctx width width := ⟨record, record⟩

lemma Frame.shared_query {ctx : RuntimeCtx .quantum} {width : Nat}
    (record : ResultFrame ctx width) : (Frame.shared record).query = record := rfl

lemma Frame.shared_point {ctx : RuntimeCtx .quantum} {width : Nat}
    (record : ResultFrame ctx width) : (Frame.shared record).point = record := rfl

/-- The actual complete-width reset consumes the point record and its own packed mask. -/
def Frame.resetCircuit {ctx : RuntimeCtx .quantum} {queryWidth resetWidth : Nat}
    {Data : Type} {encoding : BinaryLabelEncoding Data} {services : ClassicalOracleModel}
    (frame : Frame ctx queryWidth resetWidth) (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding resetWidth)
    (distinct : Function.Injective (fun index => (word.bit index).wire)) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx false :=
  measuredResetWordCircuit physical sameWires word distinct frame.point.output frame.point.mask

lemma Frame.resetCircuit_measurements {ctx : RuntimeCtx .quantum}
    {queryWidth resetWidth : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
    {services : ClassicalOracleModel} (frame : Frame ctx queryWidth resetWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding resetWidth)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (path : (frame.resetCircuit (services := services) physical sameWires word distinct).Path) :
    ResourcePool.count (model := .quantum AlgorithmGate.model .empty BitWord.model services)
      (.measurement (2 : ℕ+))
      ((frame.resetCircuit physical sameWires word distinct).resourcePool path) = resetWidth :=
  measuredResetWordCircuit_measurement_count physical sameWires word distinct
    frame.point.output frame.point.mask path

lemma Frame.resetCircuit_pack_weight {ctx : RuntimeCtx .quantum}
    {queryWidth resetWidth : Nat} {Data : Type} {encoding : BinaryLabelEncoding Data}
    {services : ClassicalOracleModel} (frame : Frame ctx queryWidth resetWidth)
    (physical : QubitLayout encoding.width)
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (word : EncodedBit.Word encoding resetWidth)
    (distinct : Function.Injective (fun index => (word.bit index).wire))
    (path : (frame.resetCircuit (services := services) physical sameWires word distinct).Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((frame.resetCircuit physical sameWires word distinct).resourcePool path) = 1 :=
  measuredResetWordCircuit_classical_weight physical sameWires word distinct
    frame.point.output frame.point.mask path

/-- Both separately allocated packages remain live through the same actual consumer. -/
def withSeparate {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (queryWidth resetWidth : Nat)
    (body : ∀ {inner : RuntimeCtx .quantum}, Transport ctx inner →
      Frame inner queryWidth resetWidth → ctx.quantumWires = inner.quantumWires →
        WorkspacePrefix ctx inner →
          Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) inner inner) :
    Circuit (.quantum AlgorithmGate.model .empty BitWord.model services) ctx ctx :=
  withCellsWithQuantumWires
    (model := .quantum AlgorithmGate.model .empty BitWord.model services) ctx (shapes queryWidth)
    fun queryCells queryDistinct queryLift _ queryWires queryExtension =>
      withCellsWithQuantumWires
        (model := .quantum AlgorithmGate.model .empty BitWord.model services) _ (shapes resetWidth)
        fun pointCells pointDistinct pointLift _ pointWires pointExtension =>
          let query := transportCells pointLift queryCells
          let frame : Frame _ queryWidth resetWidth :=
            ⟨ResultFrame.ofCells queryWidth query
              (workspaceCells_transportCells_distinct pointLift queryCells queryDistinct),
              ResultFrame.ofCells resetWidth pointCells pointDistinct⟩
          body (queryLift.compose pointLift) frame (queryWires.trans pointWires)
            (queryExtension.trans pointExtension)

/-- Every mask bit and every finite outcome cell is charged to the real allocated shape list. -/
def recordSpace (kind : ProblemKind) (width : Nat) : SpacePool kind :=
  ((shapes width).map SpacePool.ofShape).sum

lemma recordSpace_classicalBits (kind : ProblemKind) (width : Nat) :
    recordSpace kind width .classicalBits = 2 * width := by
  simp [recordSpace, shapes, SpacePool.ofShape,
    show Nat.clog 2 2 = 1 from by decide, Nat.two_mul]

lemma recordSpace_quantumSystems (width : Nat) (dimension : ℕ+) :
    recordSpace .quantum width (.quantumSystems dimension) = 0 := by
  simp [recordSpace, shapes, SpacePool.ofShape]

/-- Independent runtime records retain their complete combined classical capacity. -/
lemma separateSpace_classicalBits (kind : ProblemKind) (queryWidth resetWidth : Nat) :
    (recordSpace kind queryWidth + recordSpace kind resetWidth) .classicalBits =
      2 * (queryWidth + resetWidth) := by
  change recordSpace kind queryWidth .classicalBits +
    recordSpace kind resetWidth .classicalBits = _
  rw [recordSpace_classicalBits, recordSpace_classicalBits]
  omega

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Reset.Storage
