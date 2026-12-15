module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Observed.Source

/-! # Live source coordinates of the actual complete Seed/H block -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source

private lemma diagonal_nonzero_of_eq {Index : Type} {left right : Index → Index → ℂ}
    (same : left = right) (row : Index) (nonzero : left row row ≠ 0) :
    right row row ≠ 0 := by
  intro zero
  exact nonzero ((congrFun (congrFun same row) row).trans zero)

private abbrev retainedSeedHBlock {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (record : Store ctx × (services.HiddenState × History)) :
    DensityOperator (ctx.register.prod Reference) :=
  (Query.Sparse.Sequence.seedHState (services := services) physical stream width
      bounded environment Reference state).block
    (record.1, (record.2.1, ((record.2.2, ()), ())))

lemma seedHState_observed_entry {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel}
    (physical : Call.Sparse.Parameters params capacity ctx)
    (stream : Fin 2) (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (observed : CInputRef ctx (PointEquality.RawPointShape capacity))
    (supported : ∀ record basis reference,
      basis ≠ Query.Sparse.Seed.basis physical (originalOffsetBlank (record.1.read observed)) →
      (state.block record).matrix (basis, reference) (basis, reference) = 0)
    (record : Store ctx × (services.HiddenState × History))
    (row : (ctx.register.prod Reference).Index)
    (nonzero : (retainedSeedHBlock (services := services) physical stream width bounded
      environment Reference state record).matrix row row ≠ 0) :
    ∃ reference : Reference.Index, 0 < (state.block record).mass ∧
      Query.Sparse.Sequence.seedHReferenceEntry physical stream width bounded environment.quantum
        Reference (originalOffsetBlank (record.1.read observed)) reference row ≠ 0 := by
  let source : SeedHSource ctx Reference capacity :=
    @SeedHSource.ofData ctx Reference capacity (@ExecutionState.block _ _ _ state record)
      (originalOffsetBlank (record.1.read observed))
  have blocks : (retainedSeedHBlock (services := services) physical stream width bounded
      environment Reference state record).matrix =
      source.matrix physical stream width bounded environment.quantum :=
    Query.Sparse.Sequence.seedHState_block_matrix (services := services)
      physical stream width bounded environment Reference state record
  have actual : source.matrix physical stream width bounded environment.quantum row row ≠ 0 :=
    diagonal_nonzero_of_eq blocks row nonzero
  exact SeedHSource.supported_entry source physical stream width bounded environment.quantum
    (supported record) row actual

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
