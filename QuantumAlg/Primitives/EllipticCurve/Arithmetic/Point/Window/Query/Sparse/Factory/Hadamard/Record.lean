module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Blocks

/-! # The complete actual Seed/H block function retains the full record association -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

lemma actualState_blocks {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [historyFinite : Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History) :
    source.actualState.block =
      fun record : Store ctx × (services.HiddenState × (History × (Unit × Unit))) =>
        source.actualBlocks
          ((Sequence.seedHRecordEquiv ctx services History).symm record) := by
  funext record
  change source.actualState.block record =
    source.actualState.block ((Sequence.seedHRecordEquiv ctx services History)
      ((Sequence.seedHRecordEquiv ctx services History).symm record))
  exact (congrArg source.actualState.block
    ((Sequence.seedHRecordEquiv ctx services History).apply_symm_apply record)).symm

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
