module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Record
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Observed

/-! # Actual full-record Seed/H diagonal support under the exact history association -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

lemma actualState_diagonal_nonzero {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (record : Store ctx × (services.HiddenState × (History × (Unit × Unit))))
    (row : (ctx.register.prod Reference).Index)
    (nonzero : (source.actualState.block record).matrix row row ≠ 0) :
    (source.actualBlocks (recordWithUnitPaths
      (record.1, (record.2.1, record.2.2.1)))).matrix row row ≠ 0 := by
  have block := congrFun (actualState_blocks source) record
  rcases record with ⟨store, hidden, history, first, second⟩
  cases first
  cases second
  exact diagonal_nonzero_of_eq (congrArg DensityOperator.matrix block) row nonzero

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
