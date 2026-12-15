/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Actual

/-! # Nonzero rows come from the actual Seed and Hadamard source -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private lemma actual_seed_h_input {params : Arithmetic.Sparse.Parameters}
    {capacity : Nat} {ctx : RuntimeCtx .quantum} {Reference : Register}
    {services : ClassicalOracleModel} {History : Type} [Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (record : Store ctx × (services.HiddenState × (History × (Unit × Unit))))
    (row : (ctx.register.prod Reference).Index)
    (live : (source.fullActualBlocks record).matrix row row ≠ 0) :
    ∃ input : (ctx.register.prod Reference).Index,
      (source.state.block (record.1, (record.2.1, record.2.2.1))).matrix input input ≠ 0 ∧
      source.nativeOperator row input ≠ 0 := by
  let prior : Store ctx × (services.HiddenState × History) :=
    (record.1, (record.2.1, record.2.2.1))
  have acted :
      (source.actualBlocks (SeedHExecutionSource.recordWithUnitPaths prior)).matrix row row ≠ 0 :=
    source.fullActualBlocks_nonzero record row live
  rw [source.actualBlocks_matrix prior] at acted
  exact DensityOperator.conjugation_diagonal_source
    (source.state.block prior) source.nativeOperator row acted


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
