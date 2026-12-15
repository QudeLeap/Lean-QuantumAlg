module
import all
  QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Call.Control

/-! # A real table, environment and complete incoming state for the same runtime constructor -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

structure RuntimeBuilderSource (services : ClassicalOracleModel) (ctx : RuntimeCtx .quantum)
    (Reference : Register) (History : Type) [Fintype History] (width window : Nat) where
  table : TableFrame ctx width (2 ^ window)
  environment : (Call.Control.model services).Environment
  state : State ctx Reference (services.HiddenState × History)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
