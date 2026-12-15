module
import all QuantumAlg.Components.Kets.Amplitude
import all QuantumAlg.Components.Encoded.BitGates.WindowLookup.Reference
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Numerical.Labels
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.Paths
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.MathData
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data

/-! # Actual native and completed column operators and matrix contributions. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Source.GenericConditionalCQ

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    {Reference : Register} {History : Type}
    (labels : (Store ctx × (services.HiddenState × History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)

def completedOperator (selected : (Store ctx × (services.HiddenState × History)) →
    (ctx.register.prod Reference).Index → Prop)
    (environment : (Call.Control.model services).Environment)
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services))
    (outcome : Call.ResetOutcome (services := services) data.physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  fun row basis => @ite ℂ (selected original basis) (Classical.propDecidable _)
    ((labels original basis).prediction data.physical (Reference := Reference) basis.2 row)
    (data.fullNativeOperator environment Reference original paths outcome row basis)

end Query.Sparse.Source.GenericConditionalCQ
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Source.GenericConditionalCQ

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    {Reference : Register} {History : Type}
    (labels : (Store ctx × (services.HiddenState × History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)

def nativeContribution (environment : (Call.Control.model services).Environment)
    [Fintype History] (state : State ctx Reference (services.HiddenState × History))
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services))
    (outcome : Call.ResetOutcome (services := services) data.physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  let operator : HilbertOperator (ctx.register.prod Reference) :=
    data.fullNativeOperator (services := services) environment Reference
      (History := History) original paths outcome
  operator * (state.block original).matrix * Matrix.conjTranspose operator

end Query.Sparse.Source.GenericConditionalCQ
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
open scoped BigOperators
noncomputable section
namespace Query.Sparse.Source.GenericConditionalCQ

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
    {Reference : Register} {History : Type}
    (labels : (Store ctx × (services.HiddenState × History)) →
      (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)

def completedContribution (selected : (Store ctx × (services.HiddenState × History)) →
    (ctx.register.prod Reference).Index → Prop)
    (environment : (Call.Control.model services).Environment) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (original : Store ctx × (services.HiddenState × History))
    (paths : data.Paths (services := services))
    (outcome : Call.ResetOutcome (services := services) data.physical.frame) :
    HilbertOperator (ctx.register.prod Reference) :=
  let operator : HilbertOperator (ctx.register.prod Reference) :=
    completedOperator (params := params) (capacity := capacity) (highRemaining := highRemaining)
      (lowWidth := lowWidth) (ctx := ctx) (bounded := bounded) (services := services)
      (curve := curve) (count := count) (Branch := Branch) (Reference := Reference)
      (History := History) data labels selected environment original paths outcome
  operator * (state.block original).matrix * Matrix.conjTranspose operator

end Query.Sparse.Source.GenericConditionalCQ
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
