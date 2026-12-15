/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.SupportedRecords
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Sparse.Actual.Born

/-! # The actual sparse first-round verification has the quarter bound on legal input support -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution (State)
open ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset (PositiveReadDomain FirstWindowLargeOrder)
open QuantumAlg.EllipticCurve.FullRange.FreeWidth (recoverableEvent)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

noncomputable section

variable (capacity scalarWidth : Nat)
  (params : Arithmetic.Sparse.Parameters) (within : Arithmetic.Sparse.width params ≤ capacity)
  (odd : Arithmetic.Sparse.modulus params % 2 = 1)
  (nontrivial : 1 < Arithmetic.Sparse.modulus params)
  (services : ClassicalOracleModel) (witness : Input.Witness capacity scalarWidth)
  (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
  (environment : (Call.Control.model services).Environment) {Reference : Register}
  {History : Type} [historyFinite : Fintype History]
  (state : State (sparseRoundBase capacity scalarWidth) Reference
    (services.HiddenState × History))
  (valid : PositiveReadDomain state (sparseRoundInput capacity scalarWidth) (Input.valid
    witness))
  (large : FirstWindowLargeOrder witness)
  (sameModulus : SparseRoundModulusMatches capacity scalarWidth params witness)

include large sameModulus in
private def sparse_round_compare_prepared_record :=
  let base := sparseRoundBase capacity scalarWidth
  let empty := sparseRoundEmpty capacity scalarWidth
  let event := recoverableEvent (scalarWidth + 4) secret.secret
  let observe := @sparse_paid_same_mask_record base capacity scalarWidth empty params within odd
    nontrivial services environment Reference witness History historyFinite
  fun record legal rows => observe record event legal sameModulus large rows

include valid large sameModulus in
private def sparse_round_compare_live_record :=
  let offsets := @sparse_round_legal_record_rule capacity scalarWidth services witness environment
    Reference History historyFinite state valid large
  let rows := @sparse_round_ready_row_rule capacity scalarWidth params within odd nontrivial
    services witness environment Reference History historyFinite state valid large
  let prepare := @Factory.Prepared.canonicalPreparedCode capacity scalarWidth services
  let retained := History × prepare.Path
  let retainedFinite := pair_history_fintype History prepare.Path historyFinite
    (Circuit.pathFintype prepare)
  let compare := @sparse_round_compare_prepared_record capacity scalarWidth params within odd
    nontrivial services witness secret environment Reference retained retainedFinite large
      sameModulus
  let combine := @compare_supported_paid_records _ _ _ _ _ compare
  combine offsets rows

include valid large sameModulus in
private lemma sparse_round_born_of_paid_records :
    @SparseRoundBorn capacity scalarWidth params within odd nontrivial services witness
      secret environment Reference History historyFinite state := by
  let compare := @sparse_round_compare_live_record capacity scalarWidth params within odd
    nontrivial services witness secret environment Reference History historyFinite state
    valid large sameModulus
  refine fun original live reference => ?_
  exact measured_effect_at_reference (compare original live) reference

include valid large sameModulus in
private lemma verified_sparse_first_round_floor :
    @SparseVerifiedFirstRoundFloor capacity scalarWidth params within odd nontrivial services
      witness secret environment Reference History historyFinite state valid large :=
  let born := @sparse_round_born_of_paid_records capacity scalarWidth params within odd
    nontrivial services witness secret environment Reference History historyFinite state
    valid large sameModulus
  let quarter := @sparseVerifiedFirstRound_quarter capacity scalarWidth params within odd
    nontrivial services witness secret environment Reference History historyFinite state
  quarter valid large born

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
