module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Source
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Observed

/-! # Actual complete-record density and its genuine native operator/matrix DATA -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution EncodedBit EncodedBit.WindowLookup ClassicalRoutines.EllipticCurve
noncomputable section
namespace Query.Sparse.Source.SeedHExecutionSource

private def recordWithUnitPaths {Store Hidden History : Type}
    (record : Store × (Hidden × History)) : Store × (Hidden × ((History × Unit) × Unit)) :=
  (record.1, (record.2.1, ((record.2.2, ()), ())))

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
  {History : Type} [Fintype History]

def nativeState (source : SeedHExecutionSource params capacity ctx services Reference History) :=
  Query.Sparse.Sequence.seedHState source.physical source.stream source.width source.bounded
    source.environment Reference source.state

def actualBlocks (source : SeedHExecutionSource params capacity ctx services Reference History) :
    (Store ctx × (services.HiddenState × ((History × Unit) × Unit))) →
      DensityOperator (ctx.register.prod Reference) :=
  fun record => source.actualState.block
    (Query.Sparse.Sequence.seedHRecordEquiv ctx services History record)

lemma actual_block (source : SeedHExecutionSource params capacity ctx services Reference History)
    (record : Store ctx × (services.HiddenState × ((History × Unit) × Unit))) :
    source.actualBlocks record = source.nativeState.block record := by
  exact Query.Sparse.Sequence.seedHState_actual_block source.physical source.stream source.width
    source.bounded source.environment Reference source.state record

def referenceEntry
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (initial : Raw capacity) (reference : Reference.Index)
    (row : (ctx.register.prod Reference).Index) : ℂ :=
  Query.Sparse.Sequence.seedHReferenceEntry source.physical source.stream source.width
    source.bounded source.environment.quantum Reference initial reference row

def nativeOperator
    (source : SeedHExecutionSource params capacity ctx services Reference History) :
    HilbertOperator (ctx.register.prod Reference) :=
  Query.Sparse.Sequence.seedHReferenceOperator source.physical source.stream source.width
    source.bounded source.environment.quantum Reference

def propagatedMatrix
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (record : Store ctx × (services.HiddenState × History)) :
    HilbertOperator (ctx.register.prod Reference) :=
  source.nativeOperator * (source.state.block record).matrix * source.nativeOperator.conjTranspose

lemma actualBlocks_matrix
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (record : Store ctx × (services.HiddenState × History)) :
    (source.actualBlocks (recordWithUnitPaths record)).matrix = source.propagatedMatrix record := by
  have actual := source.actual_block (recordWithUnitPaths record)
  have native := Query.Sparse.Sequence.seedHState_block_matrix source.physical source.stream
    source.width source.bounded source.environment Reference source.state record
  exact (congrArg DensityOperator.matrix actual).trans native

end Query.Sparse.Source.SeedHExecutionSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
