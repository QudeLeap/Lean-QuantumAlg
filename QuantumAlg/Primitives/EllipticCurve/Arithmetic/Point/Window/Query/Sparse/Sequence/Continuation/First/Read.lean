/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record.Read
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Exceptional

/-!
# The actual first division record retains each later original table

The two actual query records precede the complete original division Call
and its literal inverse-enable record. Their true classical projections
retain every typed array. The complete records, hidden state, History and
all measured/native paths remain those used by the accepted execution.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Inputs
noncomputable section
open Execution EncodedBit EncodedBit.WindowLookup

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)

/-- The original two query returns and native enable retain the later table source. -/
lemma first_enabled_query_source_read {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (next : Fin 6) :
    (source.enabledQueryOriginal physical original paths).1.read
        (source.parameters next).source = original.1.read (source.parameters next).source := by
  change (source.queryReturnedStore params physical.within (services := services) 1
    (source.queryReturnedStore params physical.within (services := services)
      0 original.1 paths.1) paths.2).read (source.parameters next).source = _
  exact (sparse_query_returned_source_read (services := services) physical source 1 next
    (source.queryReturnedStore params physical.within (services := services)
      0 original.1 paths.1) paths.2).trans
    (sparse_query_returned_source_read (services := services) physical source
      0 next original.1 paths.1)

/-- The same complete division record preserves the actual later typed table. -/
lemma first_division_record_source_read {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity)) (next : Fin 6) :
    (source.actualDivisionRecord physical original paths seed outcome).1.read
        (source.parameters next).source = original.1.read (source.parameters next).source := by
  have retained := physical.completeRecord_fixedVector_read (services := services)
    (History := History × (source.enabledQueryCode physical (services := services)).Path)
    (source.arrays.column (QueryColumns.column next)) .division
    (source.enabledQueryOriginal physical original paths)
    (physical.results.directOutcomePath (services := services) (QubitLayout.canonical _)
      physical.sameWires (resultWord (Nat.le_refl capacity) .numerator) outcome seed)
  have actual : (source.actualDivisionRecord physical original paths seed outcome).1.read
      (source.parameters next).source =
      (source.enabledQueryOriginal physical original paths).1.read
        (source.parameters next).source := by
    simpa only [actualDivisionRecord, Inputs.parameters, queryParameters_source_read]
      using retained
  exact actual.trans (first_enabled_query_source_read (services := services)
    physical source original paths next)

/-- The literal inverse-enable record retains the same actual complete division return. -/
lemma first_cleared_division_source_read {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity)) (next : Fin 6) :
    (source.clearedDivisionRecord physical original paths seed outcome).1.read
        (source.parameters next).source = original.1.read (source.parameters next).source := by
  change (source.actualDivisionRecord physical original paths seed outcome).1.read
    (source.parameters next).source = _
  exact first_division_record_source_read (services := services)
    physical source original paths seed outcome next

/-- Every original later-column invariant is transported inside the actual first return. -/
lemma first_cleared_division_cycle_storage {services : ClassicalOracleModel} {History : Type}
    (original : Call.Record.StageInput (ctx := ctx) (services := services) History)
    (paths : source.Outcome (services := services) 0 × source.Outcome (services := services) 1)
    (seed : Raw capacity) (outcome : Fin (Nat.pow 2 capacity)) (next : Fin 6)
    (storage : RuntimeTable.CycleStorage (source.parameters next) original.1
      (Arithmetic.Sparse.modulus params)) :
    RuntimeTable.CycleStorage (source.parameters next)
      (source.clearedDivisionRecord physical original paths seed outcome).1
      (Arithmetic.Sparse.modulus params) := by
  exact sparse_cycle_storage_of_preserved_source (source.parameters next) original.1
    (source.clearedDivisionRecord physical original paths seed outcome).1
    (Arithmetic.Sparse.modulus params) storage
    (first_cleared_division_source_read (services := services)
      physical source original paths seed outcome next)

end
end Query.Sparse.Inputs
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
