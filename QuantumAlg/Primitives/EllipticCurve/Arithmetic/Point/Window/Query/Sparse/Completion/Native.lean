module
import all QuantumAlg.Core.Execution.State.Fibers.Decisions
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Execution.CQ
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Completion.Operators

/-! # Complete native matrix fibers of the actual cleared division program -/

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

def fullNativeBlocks
    (environment : (Call.Control.model services).Environment) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (Store ctx × (services.HiddenState ×
      (History × (data.source.clearedDivisionCode data.physical (services := services)).Path))) →
        HilbertOperator (ctx.register.prod Reference) := by
  let record :=
    data.source.fullClearedRecord (services := services) data.physical (History := History)
  let operator :=
    data.fullNativeOperator (services := services) environment Reference (History := History)
  exact ExecutionState.recordedFourSandwichBlocks (Clear := Unit) state
    (fun original paths outcome _clear => record original paths outcome)
    (fun original paths outcome _clear => operator original paths outcome)

lemma fullNativeBlocks_eq_nativeBlocks
    (environment : (Call.Control.model services).Environment) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    fullNativeBlocks data environment state = nativeBlocks data environment state := by
  classical
  funext result
  dsimp only [fullNativeBlocks, nativeBlocks, nativeContribution]
  exact ExecutionState.recordedFourSandwichBlocks_apply_decision (Clear := Unit) state
    (fun original paths outcome _clear =>
      data.source.fullClearedRecord (services := services) data.physical
        (History := History) original paths outcome)
    (fun original paths outcome _clear =>
      data.fullNativeOperator (services := services) environment Reference
        (History := History) original paths outcome) result
    (fun original paths outcome _clear => inferInstance)

lemma full_native_blocks_actual
    (environment : (Call.Control.model services).Environment) [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (fun result => (((data.source.clearedDivisionCode data.physical
      (services := services)).execute
      environment Reference state).block result).matrix) =
      fullNativeBlocks data environment state := by
  exact (native_blocks_actual data environment state).trans
    (fullNativeBlocks_eq_nativeBlocks data environment state).symm

end Query.Sparse.Source.GenericConditionalCQ
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
