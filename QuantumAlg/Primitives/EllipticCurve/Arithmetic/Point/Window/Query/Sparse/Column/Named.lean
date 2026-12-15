module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Named

/-! # Actual named reset vectors and the existing current nominal numerical prediction -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source.WindowProgramData
variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)

def namedActionVector {services : ClassicalOracleModel}
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services)) (initial seed : Raw capacity)
    (named : Fin (2 ^ capacity)) (reference : Reference.Index) :
    HilbertVector (ctx.register.prod Reference) :=
  HilbertOperator.applyVec
    (data.source.clearedDivisionOperator data.physical environment Reference original paths seed
      named)
    (windowReferenceVector data.physical initial reference)

def predictionVector {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    (math : FixedWindowColumnMathData curve count Branch) (Reference : Register)
    (reference : Reference.Index) : HilbertVector (ctx.register.prod Reference) :=
  math.prediction data.physical (Reference := Reference) reference

end Query.Sparse.Source.WindowProgramData
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
