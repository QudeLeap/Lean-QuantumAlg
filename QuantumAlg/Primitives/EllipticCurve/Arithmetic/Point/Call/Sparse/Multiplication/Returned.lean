/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Clear
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record.Read
import all QuantumAlg.Components.Classical.EllipticCurve.WindowTables.Builder.Values

/-!
# Actual complete multiplication and native-clear records retain the stored tables

The same returned record keeps the complete service state and chronological
paths. The native E clear retains the real measured Call Store. Every typed
table array is protected by its actual storage shape, without a supplied
execution or table-read certificate.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
namespace Multiplication

noncomputable section
open Execution

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Parameters params capacity ctx)

/-- Native prefix records retain an arbitrary incoming Store without inspecting its history. -/
private lemma sparse_native_before_record_store
    {services : ClassicalOracleModel} {History : Type}
    (program : UnitaryCircuit AlgorithmGate.model .empty
      (QubitLayout.canonical (Window.encoding capacity).width).toQuantum)
    (original : Record.StageInput (ctx := ctx) (services := services) History) :
    (Record.stageBeforeLabel (physical.native (services := services) program)
      (physical.nativeRecord (services := services) program) original).1 = original.1 := rfl

/-- The actual native E clear appends its literal path to the complete measured Call return. -/
def normalClearCallReturned {services : ClassicalOracleModel} {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :=
  Record.stageBeforeLabel
    (physical.native (services := services)
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))
    (physical.nativeRecord (services := services)
      (Window.Enable.program capacity physical.stream physical.width physical.widthBound))
    (normalCallReturned (services := services) (History := History) physical original path)

/-- The native clear uses and retains precisely the actual complete measured return Store. -/
lemma normalClearCallReturned_store {services : ClassicalOracleModel} {History : Type}
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    (normalClearCallReturned (services := services) (History := History)
      physical original path).1 =
      (normalCallReturned (services := services) (History := History)
        physical original path).1 := by
  exact sparse_native_before_record_store (services := services) physical
    (Window.Enable.program capacity physical.stream physical.width physical.widthBound)
    (normalCallReturned (services := services) (History := History) physical original path)

/-- All actual table arrays survive normal, measured multiplication and the final native clear. -/
lemma normalClearCallReturned_fixedVector_read {services : ClassicalOracleModel} {History : Type}
    {length : Nat} {element : CShape}
    (column : CWriteRef ctx (.fixedVector length element))
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame) :
    (normalClearCallReturned (services := services) (History := History)
      physical original path).1.read (.storage column.toCStorageRef) =
      original.1.read (.storage column.toCStorageRef) := by
  have retained := sparse_multiplication_normal_returned_read (services := services)
    (History := History) physical (.storage column.toCStorageRef)
    (fun index => by
      change (physical.results.output index).key ∉ [column.key]
      simpa only [List.mem_singleton] using Parameters.fixedVector_key_ne column
        (physical.results.output index) (by intro same; cases same))
    (by
      change physical.results.mask.key ∉ [column.key]
      simpa only [List.mem_singleton] using Parameters.fixedVector_key_ne column
        physical.results.mask (by intro same; cases same))
    (by
      change physical.scratch.key ∉ [column.key]
      simpa only [List.mem_singleton] using Parameters.fixedVector_key_ne column
        physical.scratch (by intro same; cases same)) original path
  have sameStore := normalClearCallReturned_store (services := services) (History := History)
    physical original path
  exact (congrArg (fun stored : Store ctx => stored.read (.storage column.toCStorageRef))
    sameStore).trans retained

/-- The same real return preserves every requested group-table word in all five columns. -/
lemma sparse_normal_clear_returned_tableValue
    {services : ClassicalOracleModel} {History : Type} {length : Nat}
    (curve : ClassicalAlgorithms.EllipticCurve.CurveSpec capacity)
    (table : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame ctx capacity length)
    (point : ClassicalAlgorithms.EllipticCurve.Point curve)
    (original : Record.StageInput (ctx := ctx) (services := services) History)
    (path : ResetOutcome (services := services) physical.frame)
    (values : ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table
      point original.1) :
    ClassicalRoutines.EllipticCurve.WindowTables.TableFrame.TableValue curve table point
      (normalClearCallReturned (services := services) (History := History)
        physical original path).1 := by
  intro row column
  have retained := normalClearCallReturned_fixedVector_read (services := services)
    (History := History) physical (table.finishColumns column) original path
  exact (congrArg (fun value : CShape.Value (.fixedVector length (.unsignedWord capacity)) =>
    value.get row) retained).trans (values row column)

end
end Multiplication
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call.Sparse
