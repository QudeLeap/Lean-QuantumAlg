module
import all
QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Builder.Source.Data
import all QuantumAlg.Core.Base.Model

/-! # The actual complete output State of the same runtime builder DATA -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Window.Source
open Execution ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source.RuntimeBuilderSource

variable {services : ClassicalOracleModel} {ctx : RuntimeCtx .quantum}
  {Reference : Register} {History : Type} [Fintype History] {width window : Nat}
  (source : RuntimeBuilderSource services ctx Reference History width window)

def result :=
  (source.table.runtimeCircuit (model := Call.Control.model services)).execute
    source.environment Reference source.state

lemma result_blocks : source.result.block = source.blocks := by
  rfl

end Query.Sparse.Source.RuntimeBuilderSource
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
