/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Tail.Returned
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values.Preservation
import Mathlib.Tactic.FinCases

/-!
# The actual third-query and second-Call return retains the original affine table

The next exceptional and final queries read the same five complete arrays
after the real third query, square native and complete second Call. The
existing whole-record array laws supply every later table value internally.
No independent returned-table or execution certificate is a caller input.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve

/-- The actual third-query, native and full second-Call return retains each original source. -/
lemma third_complete_returned_source_read
    {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
    (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (third : source.Outcome (services := services) 2)
    (path : Call.ResetOutcome (services := services) physical.frame) (next : Fin 6) :
    (thirdCompleteReturned (services := services) physical source original third path).1.read
        (source.parameters next).source = original.1.read (source.parameters next).source := by
  have cleared := sparse_cleared_returned_source_read (services := services)
    physical source (thirdSquareOriginal (services := services) physical source original third)
    path next
  have native := thirdSquareOriginal_store (services := services)
    physical source original third
  have read := congrArg
    (fun store : Store ctx => store.read (source.parameters next).source) native
  have retained := sparse_query_returned_source_read (services := services)
    physical source 2 next original.1 third
  exact cleared.trans (read.trans retained)

/-- The same complete affine table holds in every actual third-query and second-Call return. -/
lemma allocated_third_complete_returned_table_value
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
    ∀ third : source.Outcome (services := services) 2,
    ∀ path : Call.ResetOutcome (services := services) physical.frame,
    ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table point
      (thirdCompleteReturned (services := services) physical source original third path).1 := by
  intro source third path
  apply ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue.of_column_reads
    curve table point original.1
      (thirdCompleteReturned (services := services) physical source original third path).1 values
  intro column
  fin_cases column
  · exact third_complete_returned_source_read (services := services)
      physical source original third path 0
  · exact third_complete_returned_source_read (services := services)
      physical source original third path 1
  · exact third_complete_returned_source_read (services := services)
      physical source original third path 2
  · exact third_complete_returned_source_read (services := services)
      physical source original third path 3
  · exact third_complete_returned_source_read (services := services)
      physical source original third path 4

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
