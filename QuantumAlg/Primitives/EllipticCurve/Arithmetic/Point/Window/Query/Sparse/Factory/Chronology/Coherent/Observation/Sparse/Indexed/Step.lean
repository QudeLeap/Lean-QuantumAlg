/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.Consumer
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Native.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Phase.ClaimEquality
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Step.Input
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Entry

/-! # The sparse window advances one admissible column and all paid rows on its actual record -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window.Source

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

private def advance_verified_phase {native scheduled : Prop} (consumer : PhaseConsumer)
    (verified : native) (same : native = scheduled) (accepts : consumer.accepts = scheduled) :
    PLift consumer.produces :=
  consumer.advance (Eq.mp (same.trans accepts.symm) verified)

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
  (entry : RetainedReadoutEntry
    (chronologicalPreparedContext base capacity scalarWidth empty)
    (Nat.add scalarWidth 4) services History)
  (mask : PairedMeasuredOutcome base capacity scalarWidth empty params within odd
    nontrivial services index)

-- The admission witness, measured phase and scheduled consumer use the same entry and mask.
private def actual_sparse_step_at
    (current : @SparseIndexedEntryReady base capacity scalarWidth empty params within odd
      nontrivial data index rest entry.1) :=
  let verified := @sparse_native_phase_proved base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index rest History historyFinite
    state clear entry mask current
  let consumer := @sparse_actual_scheduled_consumer base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index rest History historyFinite
    state clear entry mask current
  let same := @sparse_native_and_scheduled_claims_agree base capacity scalarWidth empty
    params within odd nontrivial services environment Reference data external index History
    historyFinite state clear entry mask
  let accepts := @sparse_scheduled_column_claim base capacity scalarWidth empty params within
    odd nontrivial services environment Reference data external index rest History historyFinite
    state clear entry mask current
  @advance_verified_phase _ _ consumer verified same accepts

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
