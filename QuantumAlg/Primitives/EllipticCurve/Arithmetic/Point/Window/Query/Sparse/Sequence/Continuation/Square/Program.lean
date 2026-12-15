/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Native.Sparse.Accumulate.Square.Frame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Phase.Enable
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Square.Physical

/-!
# The actual paid negative-square child in the original sparse Window bank

Y is the restored source, X is the original arbitrary canonical accumulator,
and the existing zero A word is copied and uncomputed. The live digit enable
is the actual retained address-pool bit. No new bank or selector is prepared.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.SubtractSquare

noncomputable section

open Execution EncodedBit
open MeasuredUncompute.Recompute
open scoped BigOperators

local instance {Value : Type} : DecidableEq Value := Classical.decEq Value
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) {services : ClassicalOracleModel}

/-- Every actual instruction remains in the same mapped native event chronology. -/
lemma sparse_window_square_program_events : (program physical).eventTrace =
    (Arithmetic.Sparse.Accumulate.Square.program params physical.odd
      (Placement.restEncoding physical.within ports) (outer physical)).eventTrace :=
  (suffixProgram_eventTrace capacity _).trans
    (Point.Native.SparseAccumulate.Square.point_sparse_square_event_trace params
      physical.within ports physical.odd (outer physical))

/-- The literal native child retains its actual Unit path and its unchanged real Store. -/
lemma sparse_window_square_code_hasRecord
    (environment : (Call.Control.model services).Environment) :
    Hybrid.HasRecord (code physical) (physical.nativeRecord (program physical))
      (physical.nativeOperator (program physical) environment) environment :=
  physical.native_hasRecord (program physical) environment

/-- Its real operator acts on the complete original joint input at every finite History. -/
lemma sparse_window_square_code_blocks
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store ctx × (services.HiddenState × (History × (code physical).Path))) :
    (((code physical).execute environment Reference state).block result).matrix =
      ∑ original : Store ctx × (services.HiddenState × History), ∑ outcome : Unit,
        if nativeRetainedRecord (services := services) physical (program physical)
            (History := History) original outcome = result then
          nativeRetainedOperator (services := services) physical (program physical) environment
              (History := History) Reference original outcome * (state.block original).matrix *
            (nativeRetainedOperator (services := services) physical (program physical) environment
              (History := History) Reference original outcome).conjTranspose
        else 0 := by
  have actual := original_native_full_blocks physical (program physical)
    environment Reference state result
  refine actual.trans ?_
  apply Finset.sum_congr rfl
  intro original _
  apply Finset.sum_congr rfl
  intro outcome _
  exact ite_decisions_irrel _ _ _ _

end
end Query.Sparse.SubtractSquare
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
