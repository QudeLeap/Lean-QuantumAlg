/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Native
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Execution.Views
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.SeedH

/-! # Numerical columns on the same complete common Chain record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution ClassicalWorkspace
open ClassicalAlgorithms.EllipticCurve
open ClassicalRoutines.EllipticCurve.WindowTables

noncomputable section

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel} {Reference : Register} {History : Type}
  [historyFinite : Fintype History]
  (source : SeedHExecutionSource params capacity ctx services Reference History)
  {curve : CurveSpec capacity} {count : Nat} {Branch : Type}
  (labels : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
    (ctx.register.prod Reference).Index → FixedWindowColumnMathData curve count Branch)
  (selected : (Store ctx × (services.HiddenState × (History × (Unit × Unit)))) →
    (ctx.register.prod Reference).Index → Prop)

private def CommonSeedHNumericalCompletion : Prop :=
  pointSeedHCommonActualBlocks data source =
    pointSeedHCommonCompletedBlocks data source
      (fun record basis => pointVectorPrediction data.physical (labels record basis)
        Reference basis.2) selected

private def CommonSeedHSupported : Prop :=
  ∀ record basis, selected record basis →
    ¬numericalInputDomain data.physical data.table (labels record basis) record.1 basis.1 →
    (source.fullActualBlocks record).matrix basis basis = 0

private def HasWindowWidth {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} (physical : Call.Sparse.Parameters params capacity ctx)
    (highRemaining lowWidth : Nat) : Prop :=
  physical.width = Nat.add highRemaining lowWidth

private structure CommonSeedHGeometry : Prop where
  samePhysical : source.physical = data.physical
  sameStream : source.stream = data.source.stream
  sameAddressWidth : source.width = Nat.add highRemaining lowWidth
  sameWidth : HasWindowWidth data.physical highRemaining lowWidth

/-- The geometry retains the complete original common matrix family. -/
private lemma CommonSeedHGeometry.actualMatrices (geometry : CommonSeedHGeometry data source) :
    PointSeedHCommonNativeAgreement data source := by
  have width := geometry.sameAddressWidth
  have physical := geometry.samePhysical
  have stream := geometry.sameStream
  exact @point_seedH_common_native_blocks params capacity highRemaining lowWidth ctx bounded
    data services Reference History historyFinite source physical stream width

/-- All complete common records, including both native unit paths and all six query
outcomes, use the active or inactive numerical column wherever the true source supports it. -/
lemma common_seed_h_numerical_completion
    (geometry : CommonSeedHGeometry data source)
    (sameModulus : Arithmetic.Sparse.modulus params = curve.field.modulus)
    (supported : CommonSeedHSupported data source labels selected) :
    CommonSeedHNumericalCompletion data source labels selected := by
  have actual := CommonSeedHGeometry.actualMatrices data source geometry
  have numerical := point_seedH_numerical_completion data source labels selected
    sameModulus geometry.sameWidth supported
  have completed := point_seedH_actual_completion_from_density data source
    (fun record basis => pointVectorPrediction data.physical (labels record basis)
      Reference basis.2) selected numerical
  unfold PointSeedHCommonNativeAgreement at actual
  exact actual.trans (congrArg (pointWindowCommonMatrices data Reference History) completed)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
