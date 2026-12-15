/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Indexed.PhaseRecord
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.Admission
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.IndexedCut
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Native.SameCutMask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Packed.FieldAtMask
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Phase.At.Checked
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Window.Scheduled.Path.Retry.Protected.Reads

/-! # The original paid retry path has the checked phase at its unchanged mask -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling ClassicalRoutines.EllipticCurve Window.Source
open Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical

noncomputable section

variable (base : RuntimeCtx .quantum) (capacity scalarWidth : Nat)
  (empty : base.quantumWires = []) (params : Arithmetic.Sparse.Parameters)
  (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)
  (Reference : Register) (index : WindowIndex (Nat.add scalarWidth 4))
  {History : Type} [historyFinite : Fintype History]
  (state : ActualPairedRetryState base capacity scalarWidth empty services Reference History)
  (clear : retryWindowInputDomain base capacity scalarWidth empty params within odd nontrivial
    services Reference index History state)
  (entry : AffinePointNativeRecord (outer := RetryContext base capacity scalarWidth empty)
    services History)

attribute [local irreducible] native_measure_affine_domain

private def retry_phase_at_index_and_entry :=
  let position := retry_native_position_at_index scalarWidth index
  let total := Nat.add scalarWidth 4
  let outer := RetryContext base capacity scalarWidth empty
  let source := PairedWindowSource total
  let before := retry_native_before_cut scalarWidth position
  let later := retry_native_after_cut scalarWidth position
  let inputs := retry_native_column_inputs_at base capacity scalarWidth empty params
    within odd nontrivial position
  let cuts := actual_retry_phase_ports base capacity scalarWidth empty params within
    odd nontrivial position
  let code := retryPairedWindowCode base capacity scalarWidth empty params within odd
    nontrivial services index
  let codeSame := retry_window_source_code_at base capacity scalarWidth empty params within odd
    nontrivial services environment Reference index
  fun (data : OriginalAffineColumnInputs params capacity scalarWidth)
      (reference : (source.prod Reference).Index) =>
    @checked_phase_law params capacity total before later scalarWidth outer
      source inputs services environment Reference History historyFinite state clear data
      reference code codeSame position cuts.down entry

end
end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
