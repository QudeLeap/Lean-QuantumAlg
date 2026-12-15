/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Reset

/-!
# Full matrices of the actual owned-reset records

The existing entrywise equation gives this matrix equality. All original
classical fibers and every actual measurement path remain in the sum, even
when the measured writes overwrite earlier values.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call

noncomputable section

open Execution
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A
local instance (proposition : Prop) : Decidable proposition := Classical.propDecidable proposition

/-- The actual reset block matrix retains every original fiber and complete owned path. -/
lemma reset_blocks
    {Data : Type} {encoding : BinaryLabelEncoding Data} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (layout : Layout encoding capacity ctx)
    (environment : (Control.model services).Environment)
    {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (returned : Store ctx × (services.HiddenState × (History ×
      (reset (services := services) layout).Path))) :
    (((reset layout).execute environment Reference state).block returned).matrix =
      ∑ original : Store ctx × (services.HiddenState × History),
        ∑ path : ResetOutcome (services := services) layout,
          if layout.results.directWordRecord (oracles := .empty) (services := services)
              (resetTarget layout) layout.physical layout.sameWires (layout.words .numerator)
              (wordDistinct layout .numerator) original path = returned then
            resetKraus layout original.1 path environment.quantum Reference *
              (state.block original).matrix *
              (resetKraus layout original.1 path environment.quantum Reference).conjTranspose
          else 0 := by
  apply Matrix.ext
  intro row column
  simpa only [Matrix.sum_apply, Matrix.ite_apply, Matrix.zero_apply] using
    reset_block_matrix layout environment state returned row column

end

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Call
