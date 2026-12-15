/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.PaidView
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Phase.Consumer
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Mask

/-! # Expose the scheduled phase on the actual raw recorded operator and returned Store -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def scheduled_phase_claim_for_observation
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width)
    (basis : Nat → R.Index) (arithmetic : ℂ) (entry : Store ctx)
    (observation : RetaggedPhaseObservations ctx R) : Prop :=
  let position := positionForWindowIndex index
  ColumnPhaseLaw observation.raw (basis position.val) (basis (position.val + 1)) arithmetic
    (chronologicalPhaseAtCut references position.val entry branch)
    (chronologicalPhaseAtCut references (position.val + 1) observation.rawStore branch)

private lemma phase_consumer_claim
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width) (rest : List (WindowIndex width))
    (basis : Nat → R.Index) (arithmetic : ℂ) (legal : Store ctx → Prop) (entry : Store ctx)
    (observation : RetaggedPhaseObservations ctx R) (scheduled : ScheduledSuffix (index :: rest))
    (rows : legal observation.returned) :
    let actual := phase_consumer_for_observation references branch index rest basis arithmetic
      legal entry observation scheduled rows
    @Eq Prop actual.accepts
      (scheduled_phase_claim_for_observation references branch index basis arithmetic entry
        observation) :=
  rfl

private abbrev claim_at_original_arithmetic {Entry Mask : Type}
    (atWeight : ℂ → Entry → Mask → Prop) (capacity : Nat) : Entry → Mask → Prop :=
  atWeight (Inputs.originalPointWordAmplitude capacity)

private def scheduled_claim_on_recorded_reads {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {width : Nat} {R : Register}
    {Row Value : Type} {read : Row → Store ctx → Value}
    {original : Entry → Store ctx}
    (reads : ∀ entry (_ : Mask), RetaggedObservationWithReads R read (original entry))
    (references : BitPosition width → CWriteRef ctx (.finite 2))
    (branch : Branch width) (index : WindowIndex width) (basis : Nat → R.Index)
    (weight : ℂ) : Entry → Mask → Prop :=
  fun entry mask =>
    scheduled_phase_claim_for_observation references branch index basis weight (original entry)
      (reads entry mask).observation

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (external : Reference.Index)
  (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

attribute [local irreducible] chronologicalIndex positionForWindowIndex bankTerminalColumnData

private def sparse_scheduled_phase_claim_at_mask :=
  let reads := @sparse_indexed_affine_retagged_reads base capacity scalarWidth empty
    params within odd nontrivial services environment Reference data index History historyFinite
    state clear
  let branch := original_affine_branch data
  let ctx := chronologicalPreparedContext base capacity scalarWidth empty
  let total := Nat.add scalarWidth 4
  let references := @retainedWindowResults ctx total
  let label := @sparse_indexed_phase_label base capacity scalarWidth empty params
    Reference data external
  let claim := @scheduled_claim_on_recorded_reads _ _ _ total _ _ _ _ _ reads
  let coordinates := claim references branch index
  let atBasis := coordinates label
  claim_at_original_arithmetic atBasis capacity

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
