/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Terminal
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source.Execution
import all QuantumAlg.Core.Execution.Composition.Identity
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Runtime

/-!
# The complete common Point inside its actual table and feedback allocation frames

The paid table builder and the original two lexical allocators retain their
original shapes, owned bank and release order. The unique child is the actual
six-query common Chain with its one original Seed and digit Hadamards.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat}
  {outer : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)

/-- The original allocator frames provide every operand of the actual common Chain. -/
def commonFeedbackCode {tableCtx feedbackCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackAllocation : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))) :
    Circuit (Call.Control.model services) feedbackCtx feedbackCtx :=
  .embed (ContextEmbedding.identity feedbackCtx)
    ((bankColumnData data tableAllocation feedbackAllocation).commonChainCode
      (services := services))

/-- Reconstruct exactly the structural frame supplied by the real feedback allocator. -/
def commonFeedbackCellsCode {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    {inner : RuntimeCtx .quantum}
    (cells : Cells inner (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)))
    (distinct : cells.Distinct) (lift : Transport tableCtx inner)
    (separated : cells.TransportSeparated lift)
    (same : tableCtx.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix tableCtx inner) :
    Circuit (Call.Control.model services) inner inner :=
  data.commonFeedbackCode services tableAllocation
    ⟨cells, distinct, lift, separated, same, extension⟩

/-- Build the paid row table before entering the same original feedback scope. -/
def commonTableCode {tableCtx : RuntimeCtx .quantum}
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))) :
    Circuit (Call.Control.model services) tableCtx tableCtx :=
  let table := bankTableData (highRemaining := highRemaining) (lowWidth := lowWidth)
    data.frame data.row tableAllocation
  (table.runtimeCircuit (model := Call.Control.model services)).seq
    (withCellsWithQuantumWires (model := Call.Control.model services) tableCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))
      (data.commonFeedbackCellsCode services tableAllocation))

/-- Reconstruct exactly the structural frame supplied by the real table allocator. -/
def commonTableCellsCode {inner : RuntimeCtx .quantum}
    (cells : Cells inner (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (distinct : cells.Distinct) (lift : Transport outer inner)
    (separated : cells.TransportSeparated lift)
    (same : outer.quantumWires = inner.quantumWires)
    (extension : WorkspacePrefix outer inner) :
    Circuit (Call.Control.model services) inner inner :=
  data.commonTableCode services ⟨cells, distinct, lift, separated, same, extension⟩

/-- The original two allocators enclose the actual complete common Point once. -/
def commonCode : Circuit (Call.Control.model services) outer outer :=
  withCellsWithQuantumWires (model := Call.Control.model services) outer
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services)

/-- The unique terminal table child still contains the complete feedback allocation. -/
def commonTerminalCode : Circuit (Call.Control.model services)
    (AllocationSource.terminalFrameFrom (Transport.id outer) rfl
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))).1
    (AllocationSource.terminalFrameFrom (Transport.id outer) rfl
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))).1 :=
  AllocationSource.terminalCircuit (model := Call.Control.model services)
    (Transport.id outer) rfl
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services)

/-- Pop every actual table cell while retaining each complete common-Point history. -/
def commonPopTerminalMatrices (Reference : Register) (History : Type) [Fintype History]
    (matrices : CircuitBlocks (data.commonTerminalCode services) Reference History) :
    CircuitBlocks (data.commonCode services) Reference History :=
  AllocationSource.popTerminalCircuitBlocks (model := Call.Control.model services)
    (Transport.id outer) rfl Reference
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services) matrices

/-- Lexical release changes no actual native or measured path of this same new program. -/
lemma common_code_path_eq_terminal :
    (data.commonCode services).Path = (data.commonTerminalCode services).Path := by
  exact AllocationSource.allocation_path_eq_terminal (model := Call.Control.model services)
    (Transport.id outer) rfl
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services)

/-- The real table push and complete terminal execution determine every released block. -/
lemma common_execute_eq_popTerminal
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State outer Reference (services.HiddenState × History)) :
    (fun returned =>
      (((data.commonCode services).execute environment Reference state).block returned).matrix) =
      data.commonPopTerminalMatrices services Reference History
        (fun returned =>
          (((data.commonTerminalCode services).execute environment Reference
            (AllocationSource.terminalStateFrom (Transport.id outer) rfl Reference
              (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))) state)).block
            returned).matrix) := by
  exact AllocationSource.execute_eq_popTerminal (model := Call.Control.model services)
    (Transport.id outer) rfl
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))
    (data.commonTableCellsCode services) environment Reference state

end Query.Sparse.Sequence.BankScopeProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Sequence.BankScopeProgramData

variable {params : Arithmetic.Sparse.Parameters}
  {capacity rowCount highRemaining lowWidth : Nat}
  {outer tableCtx feedbackCtx : RuntimeCtx .quantum}
  (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer)
  (services : ClassicalOracleModel)

/-- Identity placement retains the actual common child and its complete joint execution. -/
lemma common_feedback_child_execute
    (tableAllocation : QuantumAllocationFrame outer outer tableCtx
      (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1))))
    (feedbackAllocation : QuantumAllocationFrame tableCtx tableCtx feedbackCtx
      (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth)))
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State feedbackCtx Reference (services.HiddenState × History)) :
    (data.commonFeedbackCode services tableAllocation feedbackAllocation).execute
      environment Reference state =
      ((bankColumnData data tableAllocation feedbackAllocation).commonChainCode
        (services := services)).execute environment Reference state := by
  exact Circuit.execute_identity_embed (allowAllocation := true)
    ((bankColumnData data tableAllocation feedbackAllocation).commonChainCode
      (services := services)) environment Reference state

end Query.Sparse.Sequence.BankScopeProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
