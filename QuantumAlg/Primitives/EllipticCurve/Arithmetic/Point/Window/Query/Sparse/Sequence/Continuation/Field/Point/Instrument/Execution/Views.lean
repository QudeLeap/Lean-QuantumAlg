/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.SeedH
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Execution

/-! # Actual whole Point matrix functions on their original Seed/H histories -/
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

/-- Read the completed original fibers through precisely the actual history inverse. -/
private def pointSeedHCompletedActualBlocks
    (prediction : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → HilbertVector (ctx.register.prod Reference))
    (selected : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → Prop) :=
  fun record => pointSeedHCompletedBlocks data seedH prediction selected
    ((Sequence.seedHDivisionRecordEquiv ctx services History
      (data.completePointCode (services := services)).Path).symm record)

/-- Reindex the actual completed full Point fibers, retaining their full original source. -/
private def pointSeedHCommonCompletedBlocks
    (source : SeedHExecutionSource params capacity ctx services Reference History)
    (prediction : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → HilbertVector (ctx.register.prod Reference))
    (selected : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → Prop) :=
  pointWindowCommonMatrices data Reference History
    (pointSeedHCompletedActualBlocks data source prediction selected)

/-- Actual Code execution transports the internally supplied full fiber density identity. -/
private lemma point_seedH_actual_completion_from_density
    (prediction : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → HilbertVector (ctx.register.prod Reference))
    (selected : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → Prop)
    (same : Inputs.pointSeedHNativeBlocks data.physical data.source Reference seedH =
      pointSeedHCompletedBlocks data seedH prediction selected) :
    pointSeedHActualBlocks data seedH =
      pointSeedHCompletedActualBlocks data seedH prediction selected := by
  unfold pointSeedHActualBlocks pointSeedHCompletedActualBlocks
  funext record
  exact (point_seedH_with_suffix_code_blocks data seedH record).trans (congrFun same _)

end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
