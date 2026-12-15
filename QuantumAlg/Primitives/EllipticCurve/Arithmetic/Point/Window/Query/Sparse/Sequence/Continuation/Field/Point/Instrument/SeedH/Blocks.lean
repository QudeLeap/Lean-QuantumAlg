/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Complete
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Completion
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Hadamard.Actual
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Program.Data.Physical

/-! # The actual Seed/H full-history input view of complete Point fibers

The native branch matrices and every full Point outcome are unchanged. The
same actual Seed/H block function supplies the complete two native Unit paths.
-/
namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution EncodedBit EncodedBit.WindowLookup
open ClassicalAlgorithms.EllipticCurve
noncomputable section
namespace Query.Sparse.Inputs
variable {params : Arithmetic.Sparse.Parameters} {capacity : Nat} {ctx : RuntimeCtx .quantum}
  (physical : Call.Sparse.Parameters params capacity ctx) (source : Inputs capacity ctx)
  {services : ClassicalOracleModel} (Reference : Register)
  {History : Type} [historyFinite : Fintype History]
  (seedH : Source.SeedHExecutionSource params capacity ctx services Reference History)

private def pointSeedHNativeBlocks :=
  fun result => pointRetainedKrausFiber (R := ctx.register.prod Reference)
    (pointCompleteRecord (services := services) (History := History × (Unit × Unit))
      physical source)
    (pointCompleteOperator (services := services) (History := History × (Unit × Unit))
      physical source seedH.environment Reference)
    result (fun record => (seedH.fullActualBlocks record).matrix)

private lemma point_complete_blocks_seedH_full_view :
    pointCompleteBlocks (services := services) physical source seedH.environment Reference
      seedH.actualState = pointSeedHNativeBlocks physical source Reference seedH := by
  unfold pointCompleteBlocks pointSeedHNativeBlocks
  rfl

end Query.Sparse.Inputs
namespace Query.Sparse.Source

/-- Complete the actual full Point family on the same complete Seed/H input blocks. -/
private def pointSeedHCompletedBlocks
    {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
    {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
    (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
    {services : ClassicalOracleModel} {Reference : Register} {History : Type}
    [historyFinite : Fintype History]
    (seedH : SeedHExecutionSource params capacity ctx services Reference History)
    (prediction : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → HilbertVector (ctx.register.prod Reference))
    (selected : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
      (ctx.register.prod Reference).Index → Prop) :=
  pointCompletedRetainedFiber seedH.fullActualBlocks
    (Inputs.pointCompleteRecord (services := services) (History := History × (Unit × Unit))
      data.physical data.source)
    (Inputs.pointCompleteOperator (services := services) (History := History × (Unit × Unit))
      data.physical data.source seedH.environment Reference)
    prediction selected

end Query.Sparse.Source

end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
