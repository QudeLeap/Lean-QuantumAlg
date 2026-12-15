/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.ActionFrame
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.RecordedPhaseJoin
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.CanonicalAffineLabel
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Window.Scheduled.Phase.Step

/-! # Canonical labels before and after a scheduled measured retry column -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling Sampling.Recovery Window.Source ClassicalRoutines.EllipticCurve
open Query.Sparse.Sequence
open QuantumFourierTransform.Semiclassical.Window.Source
open Query.Sparse.Source.PreparedReset

noncomputable section

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : RuntimeCtx.quantumWires base = List.nil)
  (params : Arithmetic.Sparse.Parameters) (within : Nat.le (Arithmetic.Sparse.width params) w)
  (odd : Nat.mod (Arithmetic.Sparse.modulus params) 2 = 1)
  (nontrivial : Nat.lt 1 (Arithmetic.Sparse.modulus params))

private def retry_canonical_labels (R : Register) (external : R.Index)
    (data : OriginalAffineColumnInputs params w s) :=
  let bank := retry_affine_bank base w s empty params within odd nontrivial data.position
  let start := current_affine_basis_canonical bank data R external
  let stop := next_affine_basis_canonical bank data R external
  (PLift.up start, PLift.up stop)

variable
  (R : Register) (witness : Input.Witness w s)
  (offset : CShape.Value (PointEquality.RawPointShape w))
  (branch : originalCompleteBranch s) (external : R.Index)
  (modulus : @AffineFieldMatches w s params witness)
  (large : @FirstWindowLargeOrder w s witness)
  (legal : @rawOffsetDomain w s witness offset)
  (good : @originalFirstGoodEvent w s witness offset branch = true)
  (index : WindowIndex (Nat.add s 4))
  (rest : List (WindowIndex (Nat.add s 4))) (ordered : ScheduledSuffix (index :: rest))

private def retry_cut_labels :=
  let data := @affine_data_at_scheduled_index params w s witness offset branch index
    modulus large legal good
  let labels := @retry_canonical_labels base w s empty params within odd nontrivial R external data
  let total := Nat.add s 4
  let ctx := RetryContext base w s empty
  let reg := RetryNativeMeasuredRegister base w s empty R
  let wires := retryPhysicalWires base w s empty
  let basis := fun cut => @pointBranchLabel w s ctx wires witness offset R cut branch external
  let move := @scheduled_path_joined_phase_at_suffix ctx total reg (retryResult base w s empty)
    branch
  fun entry returned operator legalStore retained =>
    move entry returned index rest ordered basis operator (Inputs.originalPointWordAmplitude w)
      legalStore retained _ _ labels.1.down labels.2.down

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
