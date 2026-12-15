/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Phase.Consumer
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Return
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Affine.Source
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.ActualPhaseReturn
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CanonicalAffineLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.AlignedRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Paired.ReadbackProjection
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Scheduled.Pair
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.PhaseFold
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Phase.Shape
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Aligned.Product
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CertProjections

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Entry

/-! # Apply an actual native phase to the retagged output and its retained paid rows -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
  QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def phase_consumer_for_paired_register
    (ctx : RuntimeCtx .quantum) (width : Nat) (Reference : Register) :=
  @phase_consumer_for_observation ctx width
    (@Register.prod (@RuntimeCtx.register .quantum ctx) Reference)

private abbrev sparse_indexed_phase_label
    (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
    (external : Reference.Index) :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let branch := @original_affine_branch params capacity scalarWidth data
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let wire := retained_factory_point_wires base capacity scalarWidth empty
  fun steps => @pointBranchLabel capacity scalarWidth outer wire witness offset Reference
    steps branch external

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
  (within : Nat.le (Arithmetic.Sparse.width params) capacity)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)

variable (external : Reference.Index) (index : WindowIndex (Nat.add scalarWidth 4))
  (rest : ScheduledWindowSuffix scalarWidth)

private def sparse_indexed_phase_geometry :=
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let branch := original_affine_branch data
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let outer := chronologicalRetainedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let Ref := PairedExecutionReference scalarWidth Reference
  let references := @retainedWindowResults ctx total
  let label := @sparse_indexed_phase_label base capacity scalarWidth empty params
    Reference data external
  let next := @SparsePaidSuffixStore base capacity scalarWidth empty params within odd
    nontrivial witness offset rest
  let shape := phase_consumer_for_paired_register outer total Ref
  shape references branch index rest label
    (@Inputs.originalPointWordAmplitude capacity) next


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
