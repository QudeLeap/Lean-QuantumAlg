/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.PaidView
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.NamedRows
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.Geometry
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Retagged.Phase.Consumer
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.RawNative
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Return
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.RetagFacts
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

private abbrev indexed_phase_suffix_scheduled {total : Nat}
    (index : WindowIndex total) (rest : List (WindowIndex total)) : Prop :=
  @ScheduledSuffix total (@List.cons (WindowIndex total) index rest)

private def phase_after_preserved_rows {Entry Mask : Type}
    {ctx : RuntimeCtx .quantum} {R : Register}
    {Row Value : Type} {read : Row → Store ctx → Value} {original : Entry → Store ctx}
    (view : ∀ entry (_ : Mask), RetaggedObservationWithReads R read (original entry))
    (before after : Store ctx → Prop) (ordered : Prop)
    (advance : ∀ original returned, before original →
      (∀ row, read row returned = read row original) → PLift (after returned))
    (phases : ∀ (_ : Store ctx) (observation : RetaggedPhaseObservations ctx R), ordered →
      after observation.returned → PhaseConsumer)
    (scheduled : ∀ store, before store → ordered) :=
  fun entry mask current =>
    let result := view entry mask
    let observation := result.observation
    let kept := advance (original entry) observation.returned current result.retained
    phases (original entry) observation (scheduled (original entry) current) kept.down

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
    (empty : RuntimeCtx.quantumWires base = List.nil) (params : Arithmetic.Sparse.Parameters)
    (within : Nat.le (Arithmetic.Sparse.width params) capacity)
    (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
    (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))
    (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
    (Reference : Register) (data : OriginalAffineColumnInputs params capacity scalarWidth)
  (external : Reference.Index)
  (index : WindowIndex (Nat.add scalarWidth 4))
  (rest : ScheduledWindowSuffix scalarWidth)
  {History : Type} [historyFinite : Fintype History]
  (state : RetainedPairedState base capacity scalarWidth empty services Reference History)
  (clear : PairedWindowClearAt base capacity scalarWidth empty params within odd nontrivial
    services Reference state (positionForWindowIndex index))

omit historyFinite in
private lemma sparse_indexed_entry_is_scheduled
    (original : Store (chronologicalRetainedContext base capacity scalarWidth empty))
    (current : @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest original) :
    indexed_phase_suffix_scheduled index rest :=
  current.1

private def sparse_indexed_phase_consumer :=
  let reads := @sparse_indexed_affine_retagged_reads base capacity scalarWidth empty
    params within odd nontrivial services environment Reference data index History historyFinite
    state clear
  let advance := @advance_named_sparse_rows base capacity scalarWidth empty params within
    odd nontrivial index data rest
  let consume := @sparse_indexed_phase_geometry base capacity scalarWidth empty params within
    odd nontrivial Reference data external index rest
  let before := @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
    nontrivial data index rest
  let witness := @OriginalAffineColumnInputs.witness params capacity scalarWidth data
  let offset := @OriginalAffineColumnInputs.offset params capacity scalarWidth data
  let after := @SparsePaidSuffixStore base capacity scalarWidth empty params within odd
    nontrivial witness offset rest
  let ordered := indexed_phase_suffix_scheduled index rest
  let scheduled := @sparse_indexed_entry_is_scheduled base capacity scalarWidth empty params
    within odd nontrivial data index rest
  @phase_after_preserved_rows _ _ _ _ _ _ _ _ reads before after ordered advance consume scheduled


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
