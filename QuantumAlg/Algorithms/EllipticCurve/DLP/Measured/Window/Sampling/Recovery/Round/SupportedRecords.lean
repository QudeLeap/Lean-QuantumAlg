/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Recovery.Round.Correctness
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.ReservedStore
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Input

/-! # Record admissibility and available rows after physical sparse preparation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution (State)
open ClassicalRoutines.EllipticCurve
open Query.Sparse.Source.PreparedReset (PositiveReadDomain FirstWindowLargeOrder)
open FiniteCyclicDLP.Canonical.Probability (SecretInput)

noncomputable section

private def compare_supported_paid_records {Record : Type}
    {live legal rows comparison : Record → Prop}
    (observe : ∀ record, legal record → rows record → PLift (comparison record))
    (offset : PLift (∀ record, live record → legal record))
    (ready : PLift (∀ record, live record → rows record)) :
    ∀ record, live record → PLift (comparison record) :=
  fun record positive =>
    observe record (offset.down record positive) (ready.down record positive)

private lemma measured_effect_at_reference
    {EffectType Input : Type} {matrix : EffectType → Prop} {weight : EffectType → Input → Prop}
    (observed : PLift (∃ measured, matrix measured ∧ ∀ input, weight measured input))
    (reference : Input) : ∃ measured, matrix measured ∧ weight measured reference := by
  obtain ⟨measured, entries, mass⟩ := observed.down
  exact ⟨measured, entries, mass reference⟩

private def apply_lifted_record_rule {Valid Large Result : Prop}
    (rule : Valid → Large → Result) (valid : Valid) (large : Large) : PLift Result :=
  PLift.up (rule valid large)

@[instance_reducible]
private def pair_history_fintype (Prior Path : Type) (prior : Fintype Prior)
    (paths : Fintype Path) : Fintype (Prior × Path) :=
  letI := prior
  letI := paths
  inferInstance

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

include valid large in
private def sparse_round_legal_record_rule :=
  let base := sparseRoundBase capacity scalarWidth
  let empty := sparseRoundEmpty capacity scalarWidth
  let input := sparseRoundInput capacity scalarWidth
  let offset := @Query.Sparse.Factory.raw_offset_domain base capacity scalarWidth
    (SmallOrder.Preparation.windowBaseCount scalarWidth) empty services witness input
    environment Reference History historyFinite state
  @apply_lifted_record_rule _ _ _ offset valid large

include valid large in
private def sparse_round_ready_row_rule :=
  let base := sparseRoundBase capacity scalarWidth
  let empty := sparseRoundEmpty capacity scalarWidth
  let input := sparseRoundInput capacity scalarWidth
  let rows := @actual_prepared_record_reserves_initial_suffix base capacity scalarWidth
    empty params within odd nontrivial witness services input environment Reference History
    historyFinite state
  @apply_lifted_record_rule _ _ _ rows valid large

private def rule_conclusion {Given Conclusion : Prop} (_ : Given → Conclusion) : Prop :=
  Conclusion

include valid large in
private def SparseVerifiedFirstRoundFloor : Prop :=
  let quarter := @sparseVerifiedFirstRound_quarter capacity scalarWidth params within odd
    nontrivial services witness secret environment Reference History historyFinite state
  rule_conclusion (quarter valid large)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
