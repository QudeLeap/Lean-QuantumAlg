module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Column.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data

/-! # The unchanged input-only physical domain, with actual Store and basis coordinates -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve ClassicalRoutines.EllipticCurve.WindowTables
noncomputable section
namespace Query.Sparse.Source

variable {params : Arithmetic.Sparse.Parameters} {capacity tableRows count : Nat}
    {ctx : RuntimeCtx .quantum} {curve : CurveSpec capacity} {Branch : Type}

def numericalInputDomain (physical : Call.Sparse.Parameters params capacity ctx)
    (table : TableFrame ctx capacity tableRows)
    (math : FixedWindowColumnMathData curve count Branch)
    (store : Store ctx) (basis : ctx.register.Index) : Prop :=
  basis = Seed.basis physical (math.initial (params := params) (ctx := ctx) physical) ∧
    TableFrame.TableValue curve table math.point store ∧
    math.admissible = true ∧
    math.firstGroup = math.prefixPoint ∧
    (math.selection math.branch math.step = true → math.selectedGroup = math.stepPoint) ∧
    (math.selection math.branch math.step = true →
      math.selectedValue = math.currentPoint (params := params) (ctx := ctx) physical) ∧
    math.enabled (params := params) (ctx := ctx) physical = math.selection math.branch math.step

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
