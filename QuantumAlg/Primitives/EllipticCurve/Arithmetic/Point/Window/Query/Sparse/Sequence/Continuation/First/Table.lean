/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.First.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values.Preservation
import Mathlib.Tactic.FinCases

/-!
# The actual complete first return retains the same original certified table

All five complete arrays are read from the actual returned Store. The
existing framed Call and two-query record read laws retain each array;
the existing original-table preservation law then retains every row.
No second table certificate is supplied by the caller.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

/-- The two actual queries, whole division Call and inverse enable retain all original rows. -/
lemma allocated_first_cleared_division_table_value
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {History : Type}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (bounded : Nat.le (Nat.add highRemaining lowWidth) 15)
    (fits : Nat.le (Nat.pow 2 lowWidth) capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity
      (Nat.pow 2 (Nat.add (Nat.add highRemaining lowWidth) 1)))
    (feedback : Sampling.Storage.Frame ctx capacity capacity (Nat.pow 2 lowWidth))
    (curve : CurveSpec capacity) (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue
      curve table point original.1) :
    let source := Query.Sparse.Sequence.allocatedInputs physical.sameWires physical.stream
      bounded fits table feedback
    ∀ paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1,
    ∀ seed : Raw capacity, ∀ outcome : Fin (Nat.pow 2 capacity),
    ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table point
      (source.clearedDivisionRecord physical original paths seed outcome).1 := by
  intro source paths seed outcome
  apply ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue.of_column_reads
    curve table point original.1
      (source.clearedDivisionRecord physical original paths seed outcome).1 values
  intro column
  fin_cases column
  · exact first_cleared_division_source_read (services := services)
      physical source original paths seed outcome 0
  · exact first_cleared_division_source_read (services := services)
      physical source original paths seed outcome 1
  · exact first_cleared_division_source_read (services := services)
      physical source original paths seed outcome 2
  · exact first_cleared_division_source_read (services := services)
      physical source original paths seed outcome 3
  · exact first_cleared_division_source_read (services := services)
      physical source original paths seed outcome 4

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
