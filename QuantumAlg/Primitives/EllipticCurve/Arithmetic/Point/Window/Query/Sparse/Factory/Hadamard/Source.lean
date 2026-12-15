module
import all QuantumAlg.Core.Base.Model
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Seed
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Digit

/-! # The inputs and actual state of the seed and digit Hadamards -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
noncomputable section
namespace Query.Sparse.Source

structure SeedHExecutionSource (params : Arithmetic.Sparse.Parameters) (capacity : Nat)
    (ctx : RuntimeCtx .quantum) (services : ClassicalOracleModel) (Reference : Register)
    (History : Type) [Fintype History] where
  physical : Call.Sparse.Parameters params capacity ctx
  stream : Fin 2
  width : Nat
  bounded : width ≤ 15
  environment : (Call.Control.model services).Environment
  state : State ctx Reference (services.HiddenState × History)

namespace SeedHExecutionSource

variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
  {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
  {History : Type} [Fintype History]

def ofData (physical : Call.Sparse.Parameters params capacity ctx) (stream : Fin 2)
    (width : Nat) (bounded : width ≤ 15)
    (environment : (Call.Control.model services).Environment)
    (state : State ctx Reference (services.HiddenState × History)) :
    SeedHExecutionSource params capacity ctx services Reference History := by
  refine @SeedHExecutionSource.mk params capacity ctx services Reference History
    ‹Fintype History› physical stream width bounded environment ?_
  exact state

def actualState (source : SeedHExecutionSource params capacity ctx services Reference History) :=
  (((Query.Sparse.Seed.code (services := services) source.physical).seq
    (Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
      (allowAllocation := false)
      (Query.Sparse.Sequence.digitH source.physical.sameWires source.stream source.width
        source.bounded))).execute source.environment Reference source.state)

end SeedHExecutionSource
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
