/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Mask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Indexed.Scheduled.Claim

/-! # The scheduled phase claim at the exact physical entry and mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Query.Sparse.Sequence Window.Source ClassicalAlgorithms.Modular
open ClassicalRoutines.EllipticCurve Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window
open QuantumFourierTransform.Semiclassical.Window.Source
open QuantumAlg.EllipticCurve.FullRange

noncomputable section

attribute [local irreducible] retype_raw_fed_aligned_kernel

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

attribute [local irreducible] sparse_scheduled_phase_claim_at_mask sparse_mask_for_scheduled_claim

private def scheduled_claim_on_readout :
    RetainedReadoutEntry (chronologicalPreparedContext base capacity scalarWidth empty)
      (Nat.add scalarWidth 4) services History →
    ScheduledPhaseReadoutMask base capacity scalarWidth empty params within odd nontrivial
      services index → Prop := by
  dsimp only [ScheduledPhaseReadoutMask]
  exact @sparse_scheduled_phase_claim_at_mask base capacity scalarWidth empty params
    within odd nontrivial services environment Reference data external index History historyFinite
    state clear

private def sparse_literal_scheduled_phase_claim :=
  let claim := @scheduled_claim_on_readout base capacity scalarWidth empty params
    within odd nontrivial services environment Reference data external index History historyFinite
    state clear
  let decode := @sparse_mask_for_scheduled_claim base capacity scalarWidth empty params within
    odd nontrivial services index
  @scheduled_result_on_measured_mask _ _ _ _ claim decode

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
