/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Support.Step
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.LiveReturn

/-! # Actual supported measured windows preserve the two-label and legal-record invariant -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution

noncomputable section

private def SupportedPairRecords {Record : Type} [Fintype Record] {R : Register}
    (state : ExecutionState Record R) (left right : R.Index) (legal : Record → Prop) : Prop :=
  (∀ entry, PairRowSupport (state.block entry).matrix left right) ∧
    ∀ entry, 0 < (state.block entry).mass → legal entry

private lemma supported_singleton_pair_records
    {Original : Type} [Fintype Original] {R : Register}
    (decision : DecidableEq Original) (original : Original) (test : NormalizedVector R)
    (first last : R.Index) (legal : Original → Prop)
    (present : legal original)
    (supported : ∀ row, row ≠ first ∧ row ≠ last → test row = 0) :
    SupportedPairRecords
      (@ExecutionState.ofValue Original _ R decision original (DensityOperator.ofPure test))
      first last legal := by
  refine ⟨singleton_pair_row_support decision original test first last supported, ?_⟩
  intro entry active
  have arrived := positive_singleton_record_eq decision original entry (DensityOperator.ofPure
    test) active
  exact arrived.symm ▸ present

private structure PairStepColumns {Original Outcome Returned : Type}
    [Fintype Original] [Fintype Outcome] [Fintype Returned]
    {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
    (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)
    (first last nextFirst nextLast : R.Index)
    (legal : Original → Prop) (returnedLegal : Returned → Prop) : Prop where
  firstColumn : ∀ entry outcome, legal entry →
    ∃ weight, PointColumnAction (step.kernel.operator entry outcome) first nextFirst weight
  lastColumn : ∀ entry outcome, legal entry →
    ∃ weight, PointColumnAction (step.kernel.operator entry outcome) last nextLast weight
  sameRecord : ∀ entry outcome, legal entry → returnedLegal (step.kernel.record entry outcome)

private lemma supported_pair_records_advance
    {Original Outcome Returned : Type} [Fintype Original] [Fintype Outcome] [Fintype Returned]
    {R : Register} {state : ExecutionState Original R} {returned : ExecutionState Returned R}
    (step : AlignedMeasuredColumn (Outcome := Outcome) state returned)
    (first last nextFirst nextLast : R.Index)
    (legal : Original → Prop) (returnedLegal : Returned → Prop)
    (supported : SupportedPairRecords state first last legal)
    (columns : PairStepColumns step first last nextFirst nextLast legal returnedLegal) :
    SupportedPairRecords returned nextFirst nextLast returnedLegal :=
  ⟨observed_pair_support_step step first last nextFirst nextLast supported.1
      (fun entry outcome present => columns.firstColumn entry outcome (supported.2 entry present))
      (fun entry outcome present => columns.lastColumn entry outcome (supported.2 entry present)),
    live_record_invariant_through_window step legal returnedLegal supported.2 columns.sameRecord⟩

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
