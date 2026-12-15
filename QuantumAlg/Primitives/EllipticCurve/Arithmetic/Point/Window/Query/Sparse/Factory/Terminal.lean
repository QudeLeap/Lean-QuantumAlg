module
import all QuantumAlg.Core.Execution.Classical.Workspace.Allocate.Quantum.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Column.Physical

/-! # The physical column at the terminal table and feedback frames -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution ClassicalWorkspace
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Sequence

def terminalTableFrame (outer : RuntimeCtx .quantum) (capacity highRemaining lowWidth : Nat) :=
  AllocationSource.terminalFrameFrom (Transport.id outer) rfl
    (Outer.tableShapes capacity (2 ^ (highRemaining + lowWidth + 1)))

def terminalFeedbackFrame (tableCtx : RuntimeCtx .quantum) (capacity lowWidth : Nat) :=
  AllocationSource.terminalFrameFrom (Transport.id tableCtx) rfl
    (Sampling.Storage.shapes (.shared capacity) (2 ^ lowWidth))

def bankTerminalColumnData {params : Arithmetic.Sparse.Parameters}
    {capacity rowCount highRemaining lowWidth : Nat} {outer : RuntimeCtx .quantum}
    (data : BankScopeProgramData params capacity rowCount highRemaining lowWidth outer) :=
  bankColumnData data (terminalTableFrame outer capacity highRemaining lowWidth).2
    (terminalFeedbackFrame (terminalTableFrame outer capacity highRemaining lowWidth).1
      capacity lowWidth).2

end Query.Sparse.Sequence
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
