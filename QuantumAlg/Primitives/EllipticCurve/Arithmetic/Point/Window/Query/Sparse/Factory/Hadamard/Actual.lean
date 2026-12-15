module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Record.Diagonal

/-! # The actual complete Seed/H output block function as density data -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

def fullActualBlocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History) :
    (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      DensityOperator (ctx.register.prod Reference) :=
  source.actualState.block

lemma fullActualBlocks_eq {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History) :
    source.fullActualBlocks = source.actualState.block := rfl

lemma fullActualBlocks_nonzero {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (record : Store ctx × (services.HiddenState × (History × (Unit × Unit))))
    (row : (ctx.register.prod Reference).Index)
    (nonzero : (source.fullActualBlocks record).matrix row row ≠ 0) :
    (source.actualBlocks (recordWithUnitPaths
      (record.1, (record.2.1, record.2.2.1)))).matrix row row ≠ 0 := by
  exact actualState_diagonal_nonzero source record row nonzero

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
