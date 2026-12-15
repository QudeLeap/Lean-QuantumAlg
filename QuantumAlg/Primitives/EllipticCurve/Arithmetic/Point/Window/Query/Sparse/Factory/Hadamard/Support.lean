module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Blocks
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Observed
import all QuantumAlg.Core.Base.Model

/-! # Actual complete-record Seed/H support from the same input density and numerical amplitude -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

lemma observed_entry_at {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [Fintype History]
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (observed : CInputRef ctx (PointEquality.RawPointShape capacity))
    (record : Store ctx × (services.HiddenState × History))
    (supported : ∀ basis reference,
      basis ≠ Query.Sparse.Seed.basis source.physical
        (originalOffsetBlank (record.1.read observed)) →
      (source.state.block record).matrix (basis, reference) (basis, reference) = 0)
    (row : (ctx.register.prod Reference).Index)
    (nonzero : (source.actualBlocks (recordWithUnitPaths record)).matrix row row ≠ 0) :
    ∃ reference : Reference.Index, 0 < (source.state.block record).mass ∧
      source.referenceEntry (originalOffsetBlank (record.1.read observed)) reference row ≠ 0 := by
  let density : SeedHSource ctx Reference capacity :=
    @SeedHSource.ofData ctx Reference capacity (source.state.block record)
      (originalOffsetBlank (record.1.read observed))
  have actual := diagonal_nonzero_of_eq (source.actualBlocks_matrix record) row nonzero
  exact SeedHSource.supported_entry density source.physical source.stream
    source.width source.bounded source.environment.quantum supported row actual

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
