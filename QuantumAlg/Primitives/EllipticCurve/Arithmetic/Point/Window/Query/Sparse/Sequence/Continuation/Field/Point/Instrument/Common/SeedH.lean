/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.History.Child
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common

/-! # The actual original Seed/H constructor and full common history -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
noncomputable section
namespace Query.Sparse.Source

/-- The block matrices of the actual original Seed/H with the complete Point suffix. -/
private def pointSeedHActualBlocks
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {Reference : Register} {History : Type}
    [historyFinite : Fintype History]
    (seedH : SeedHExecutionSource params capacity ctx services Reference History) :=
  fun record =>
    (((seedH.withSuffix (data.completePointCode (services := services))).execute
      seedH.environment Reference seedH.state).block record).matrix

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}
  (environment : (Call.Control.model services).Environment) (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (state : State ctx Reference (services.HiddenState × History))

/-- The actual original constructor produces exactly the same full suffix AST. -/
private lemma point_window_seedH_suffix_literal :
    let seedH := @SeedHExecutionSource.ofData params capacity ctx services Reference History
      historyFinite data.physical data.source.stream
      (data.source.highRemaining + data.source.lowWidth) data.source.bounded environment state
    seedH.withSuffix (data.completePointCode (services := services)) =
      ((Seed.code (services := services) data.physical).seq
      ((Circuit.unitary (operations := BitWord.model) (classicalOracles := services)
        (allowAllocation := false)
        (Sequence.digitH data.source.sameWires data.source.stream
          (data.source.highRemaining + data.source.lowWidth) data.source.bounded)).seq
        (data.completePointCode (services := services)))) := by
  rfl

/-- The original prepared source executes with the complete original common history. -/
private lemma point_window_seedH_common_execute :
    let seedH := @SeedHExecutionSource.ofData params capacity ctx services Reference History
      historyFinite data.physical data.source.stream
      (data.source.highRemaining + data.source.lowWidth) data.source.bounded environment state
    (seedH.withSuffix (data.completePointCode (services := services))).execute
      environment Reference state =
      ((data.commonChainCode (services := services)).execute environment Reference state).mapHistory
        (WindowProgramData.transportHistory
          (pointWindowSuffixCommonPaths data (services := services))) := by
  intro seedH
  simp only [seedH]
  exact point_window_suffix_common_execute data environment Reference state

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
