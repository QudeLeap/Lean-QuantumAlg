/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Observation.Reads
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.AlignedRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.ActualPhaseReturn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CanonicalAffineLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.ReadbackProjection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Entry

/-! # The scheduled outcome carries its actual raw and retagged observations -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
    (within : Arithmetic.Sparse.width params ≤ capacity)
    (odd : Arithmetic.Sparse.modulus params % 2 = 1)
    (nontrivial : 1 < Arithmetic.Sparse.modulus params)
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))
private def sparse_indexed_retagged_reads (spec : ModulusSpec capacity) :=
  let total := Nat.add scalarWidth 4
  let position := @positionForWindowIndex (Nat.add scalarWidth 4) index
  let numerical : Sampling.WindowIndex total := @Sampling.chronologicalIndex total position
  let bank := chronologicalBankProgramData base capacity scalarWidth empty params
    within odd nontrivial numerical
  let fit := chronological_window_within numerical capacity
  let coordinates := @chronologicalCutCoordinates total capacity position
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let last := pairedWindowCode base capacity scalarWidth empty params within odd nontrivial
    services index
  let same := paired_window_code_at base capacity scalarWidth empty params within odd
    nontrivial services index
  let choose := retained_row_choice base capacity scalarWidth empty params within
    odd nontrivial position
  @retained_bank_observations_with_reads params capacity _ _ _ total _ _ _ ctx
    bank fit (PairedWindowSource total) coordinates services environment spec
    Reference History historyFinite state clear last same
    (ChronologicalPosition scalarWidth) choose



end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
