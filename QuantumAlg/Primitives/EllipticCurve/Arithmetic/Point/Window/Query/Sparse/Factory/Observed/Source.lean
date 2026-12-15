module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard

/-! # Actual full density and complete raw label for one fixed source record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source

structure SeedHSource (ctx : RuntimeCtx .quantum) (Reference : Register) (capacity : Nat) where
  density : DensityOperator (ctx.register.prod Reference)
  initial : Raw capacity

namespace SeedHSource

variable {ctx : RuntimeCtx .quantum} {Reference : Register} {capacity : Nat}

def ofData (density : DensityOperator (ctx.register.prod Reference)) (initial : Raw capacity) :
    SeedHSource ctx Reference capacity :=
  @SeedHSource.mk ctx Reference capacity density initial

def matrix (source : SeedHSource ctx Reference capacity)
    {params : Arithmetic.Sparse.Parameters} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    HilbertOperator (ctx.register.prod Reference) :=
  Query.Sparse.Sequence.seedHReferenceOperator physical stream width bounded environment Reference *
    source.density.matrix *
    (Query.Sparse.Sequence.seedHReferenceOperator physical stream width bounded environment
      Reference).conjTranspose

lemma matrix_apply (source : SeedHSource ctx Reference capacity)
    {params : Arithmetic.Sparse.Parameters} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation) :
    source.matrix physical stream width bounded environment =
      Query.Sparse.Sequence.seedHReferenceOperator physical stream width bounded environment
        Reference *
        source.density.matrix *
        (Query.Sparse.Sequence.seedHReferenceOperator physical stream width bounded environment
          Reference).conjTranspose := rfl

lemma supported_entry (source : SeedHSource ctx Reference capacity)
    {params : Arithmetic.Sparse.Parameters} (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : OracleModel.empty.Interpretation)
    (supported : ∀ basis reference, basis ≠ Query.Sparse.Seed.basis physical source.initial →
      source.density.matrix (basis, reference) (basis, reference) = 0)
    (row : (ctx.register.prod Reference).Index)
    (nonzero : source.matrix physical stream width bounded environment row row ≠ 0) :
    ∃ reference : Reference.Index, 0 < source.density.mass ∧
      Query.Sparse.Sequence.seedHReferenceEntry physical stream width bounded environment
        Reference source.initial reference row ≠ 0 := by
  obtain ⟨reference, coefficient, positive⟩ :=
    Query.Sparse.Sequence.seedH_reference_entry_of_quantum_support physical stream width bounded
      environment Reference source.density source.initial supported row nonzero
  exact ⟨reference, positive, coefficient⟩

end SeedHSource
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
