/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Runtime.Cycle.Store.Array
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Multiplication.Returned
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Store
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Query.Exceptional.Target

/-!
# The fourth paid query consumes the actual cleared multiplication return

The chronological Store is the first projection of the original complete
record. The same record retains all service state, History and paid paths.
Typed array reads supply the next query's existing storage conditions
internally, for every original outcome. No execution or read certificate
is supplied in place of an actual previous child.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs

noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

/-- The existing storage predicate transports along the actual equality of its source read. -/
private lemma sparse_cycle_storage_of_preserved_source
    {Data : Type} {encoding : BinaryLabelEncoding Data} {ctx : RuntimeCtx .quantum}
    {wordWidth lowWidth highRemaining : Nat}
    (parameters : RuntimeTable.CycleParameters encoding ctx wordWidth lowWidth highRemaining)
    (before after : Store ctx) (modulus : Nat)
    (storage : RuntimeTable.CycleStorage parameters before modulus)
    (same : after.read parameters.source = before.read parameters.source) :
    RuntimeTable.CycleStorage parameters after modulus := by
  refine ⟨?_, storage.outputDistinct, storage.protection, storage.outputFree, storage.maskFree⟩
  intro top address
  simpa only [RuntimeTable.storedWordTable, same] using storage.canonical top address

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- Every actual paid query outcome retains every typed complete array. -/
lemma sparse_query_record_fixedVector_read
    {services : ClassicalOracleModel} {length : Nat} {element : CShape}
    (occurrence : Fin 6) (column : CWriteRef ctx (.fixedVector length element))
    (store : Store ctx) (path : source.Outcome (services := services) occurrence) :
    (source.record params physical.within (services := services) occurrence store path).1.read
        (.storage column.toCStorageRef) = store.read (.storage column.toCStorageRef) := by
  exact (source.parameters occurrence).insertedRecord_read_array (services := services)
    (source.body params physical.within occurrence) column.toCStorageRef store path

/-- A later query reads the same original column in the real earlier query return Store. -/
lemma sparse_query_returned_source_read {services : ClassicalOracleModel}
    (occurrence nextOccurrence : Fin 6) (store : Store ctx)
    (path : source.Outcome (services := services) occurrence) :
    (source.queryReturnedStore params physical.within (services := services)
      occurrence store path).read (source.parameters nextOccurrence).source =
        store.read (source.parameters nextOccurrence).source := by
  have retained := sparse_query_record_fixedVector_read (services := services) physical source
    occurrence (source.arrays.column (QueryColumns.column nextOccurrence)) store path
  simpa only [queryReturnedStore, Inputs.parameters, queryParameters_source_read] using retained

/-- Original next-column storage conditions hold in that same actual query return Store. -/
lemma sparse_query_returned_cycle_storage {services : ClassicalOracleModel}
    (occurrence nextOccurrence : Fin 6) (store : Store ctx)
    (path : source.Outcome (services := services) occurrence)
    (storage : RuntimeTable.CycleStorage (source.parameters nextOccurrence) store
      (Arithmetic.Sparse.modulus params)) :
    RuntimeTable.CycleStorage (source.parameters nextOccurrence)
      (source.queryReturnedStore params physical.within (services := services)
        occurrence store path) (Arithmetic.Sparse.modulus params) := by
  exact sparse_cycle_storage_of_preserved_source (source.parameters nextOccurrence) store
    (source.queryReturnedStore params physical.within (services := services) occurrence store path)
    (Arithmetic.Sparse.modulus params) storage
    (sparse_query_returned_source_read physical source occurrence nextOccurrence store path)

/-- The exact original cleared Call record, projected only to its actual classical Store. -/
def clearedMultiplicationReturnedStore {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (path : Call.ResetOutcome (services := services) physical.frame) : Store ctx :=
  (Call.Sparse.Multiplication.normalClearCallReturned (services := services) (History := History)
    physical original path).1

/-- The cleared multiplication's real returned Store retains this next query's source column. -/
lemma sparse_cleared_returned_source_read
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (path : Call.ResetOutcome (services := services) physical.frame) (occurrence : Fin 6) :
    (clearedMultiplicationReturnedStore (services := services) (History := History)
      physical original path).read (source.parameters occurrence).source =
        original.1.read (source.parameters occurrence).source := by
  have retained := Call.Sparse.Multiplication.normalClearCallReturned_fixedVector_read
    (services := services) (History := History) physical
    (source.arrays.column (QueryColumns.column occurrence)) original path
  simpa only [clearedMultiplicationReturnedStore, Inputs.parameters, queryParameters_source_read]
    using retained

/-- The actual returned Store internally supplies the next paid query's original invariants. -/
lemma sparse_cleared_returned_cycle_storage
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (path : Call.ResetOutcome (services := services) physical.frame) (occurrence : Fin 6)
    (storage : RuntimeTable.CycleStorage (source.parameters occurrence) original.1
      (Arithmetic.Sparse.modulus params)) :
    RuntimeTable.CycleStorage (source.parameters occurrence)
      (clearedMultiplicationReturnedStore (services := services) (History := History)
        physical original path) (Arithmetic.Sparse.modulus params) := by
  exact sparse_cycle_storage_of_preserved_source (source.parameters occurrence) original.1
    (clearedMultiplicationReturnedStore (services := services) (History := History)
      physical original path) (Arithmetic.Sparse.modulus params) storage
    (sparse_cleared_returned_source_read physical source original path occurrence)

/-- The real fourth query consumes every actual cleared Call return and every original path. -/
lemma sparse_post_multiplication_exceptional_column
    {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (callPath : Call.ResetOutcome (services := services) physical.frame)
    (environment : (Call.Control.model services).Environment)
    (Reference : Register) (reference : Reference.Index)
    (queryPath : source.Outcome (services := services) 3)
    (input numerator : Fin (2 ^ capacity)) (flags : Frame.Controls) (address : Address)
    (inputBound : input.val < Arithmetic.Sparse.modulus params)
    (numeratorBound : numerator.val < Arithmetic.Sparse.modulus params)
    (storage : RuntimeTable.CycleStorage (source.parameters 3) original.1
      (Arithmetic.Sparse.modulus params)) :
    let returned := clearedMultiplicationReturnedStore (services := services) (History := History)
      physical original callPath
    let initial := seededQueryRaw (Arithmetic.Sparse.modulus params) capacity
      physical.inversionWithin input numerator flags address
    let stages := queryStages params physical.within source.stream source.highRemaining
      source.lowWidth source.bounded source.fits
      (RuntimeTable.storedWordTable (source.parameters 3) returned) 3 initial
    HilbertOperator.applyVec
      (source.operator params physical.within 3 environment Reference returned queryPath)
      (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity) (ctx := ctx)
        (QubitLayout.canonical (encoding capacity).width) source.sameWires initial
        (Reference := Reference) reference) =
      RuntimeTable.paidScaledVector (R := ctx.register.prod Reference) capacity
        (encodedReferenceVector (Data := Raw capacity) (encoding := encoding capacity) (ctx := ctx)
          (QubitLayout.canonical (encoding capacity).width) source.sameWires
          (seededQueryRaw (Arithmetic.Sparse.modulus params) capacity physical.inversionWithin
            input ((QueryColumns.assignment (3 : Fin 6)).target.value stages.2.1.1) flags address)
          (Reference := Reference) reference) := by
  intro returned initial stages
  have actualStorage := sparse_cleared_returned_cycle_storage (services := services)
    (History := History) physical source original callPath 3 storage
  exact input_seeded_exceptional_target_column params physical.within source 3 (by decide)
    returned environment Reference reference queryPath physical.inversionWithin input numerator
    flags address inputBound numeratorBound actualStorage

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
