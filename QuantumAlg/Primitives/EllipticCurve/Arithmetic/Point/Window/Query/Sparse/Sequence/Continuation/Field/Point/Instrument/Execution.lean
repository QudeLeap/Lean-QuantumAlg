/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.SeedH.Blocks
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History.Child.Blocks

/-! # Actual whole Point execution after the unique original Seed/H section

Both native Unit coordinates and every full suffix path are transported by
the original history association, without changing the executed circuit.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source
variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel} {Reference : Register} {History : Type}
  [historyFinite : Fintype History]
  (seedH : SeedHExecutionSource params capacity ctx services Reference History)

/-- The original complete Point constructor is this same literal AST. -/
private lemma point_complete_original_literal :
    data.completePointCode (services := services) =
      ((((data.source.clearedDivisionCode data.physical (services := services)).seq
        (data.source.code params data.physical.within (services := services) 2)).seq
          (Inputs.enabledSquareCallCode (services := services) data.physical)).seq
            (Inputs.pointTailCode (services := services) data.physical data.source)) := by
  rfl

private lemma point_seedH_literal_code_blocks (record) :
    (((data.completePointCode (services := services)).execute seedH.environment Reference
      seedH.actualState).block record).matrix =
      Inputs.pointSeedHNativeBlocks data.physical data.source Reference seedH record := by
  have actual := @Inputs.point_complete_code_blocks params capacity ctx data.physical data.source
    services seedH.environment Reference _ _ seedH.actualState record
  have view := Inputs.point_complete_blocks_seedH_full_view data.physical data.source Reference
    seedH
  dsimp only [WindowProgramData.completePointCode, WindowProgramData.divisionThenThirdCode,
    WindowProgramData.multiplicationSuffixCode, WindowProgramData.fourthReflectionCode,
    WindowProgramData.finalQueriesCode, WindowProgramData.unseedPointProgram,
    Inputs.enabledSquareCallCode, Inputs.squareCallCode,
    Call.Sparse.Multiplication.normalClearCode, Call.Sparse.Multiplication.normalPairCode,
    Inputs.pointTailCode, Inputs.fourthGroupCode, Inputs.controlledReflectionCode,
    Inputs.normalReflectionCode, Inputs.reflectionClearCode, Inputs.finalQueriesCode,
    Inputs.lastQueryCode, Inputs.unseedProgram] at actual ⊢
  with_reducible_and_instances
    exact actual.trans (congrFun view record)

private lemma point_seedH_with_suffix_code_blocks (record) :
    (((seedH.withSuffix (data.completePointCode (services := services))).execute
      seedH.environment Reference seedH.state).block record).matrix =
      Inputs.pointSeedHNativeBlocks data.physical data.source Reference seedH
        ((Sequence.seedHDivisionRecordEquiv ctx services History
          (data.completePointCode (services := services)).Path).symm record) := by
  have moved := SeedHExecutionSource.withSuffix_block seedH
    (data.completePointCode (services := services)) record
  have matrix := congrArg
    (fun density : DensityOperator (ctx.register.prod Reference) => density.matrix) moved
  exact matrix.trans (point_seedH_literal_code_blocks data seedH _)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
