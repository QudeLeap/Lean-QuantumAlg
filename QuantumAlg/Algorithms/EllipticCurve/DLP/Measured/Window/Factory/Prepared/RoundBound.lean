/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.CalibratedMass
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Factory.Prepared.Continuation
import all QuantumAlg.Algorithms.EllipticCurve.DLP.Measured.Window.Sampling.Born

/-! # Combine the actual paid preparation and its same-record continuation -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Factory.Prepared

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open FullRange FullRange.FreeWidth
open FiniteCyclicDLP.Canonical.Probability (SecretInput)
open scoped BigOperators

attribute [local instance] Classical.decEq

private abbrev canonicalBase (w scalarWidth : Nat) := Input.Context.pre .quantum w scalarWidth

private abbrev canonicalCount (scalarWidth : Nat) :=
  SmallOrder.Preparation.windowBaseCount scalarWidth

private abbrev canonicalEmpty (w scalarWidth : Nat) :=
  Input.Context.quantumWires .quantum w scalarWidth

private abbrev canonicalPreparedCode (w scalarWidth : Nat) (services : ClassicalOracleModel) :=
  code (canonicalBase w scalarWidth) w scalarWidth (canonicalCount scalarWidth)
    (canonicalEmpty w scalarWidth) services (Input.Context.reference .quantum w scalarWidth)

private abbrev canonicalPreparedContext (w scalarWidth : Nat) :=
  context (canonicalBase w scalarWidth) w scalarWidth (canonicalCount scalarWidth)
    (canonicalEmpty w scalarWidth)

private def canonicalBasis (w scalarWidth : Nat)
    (store : Store (canonicalPreparedContext w scalarWidth)) :
    (canonicalPreparedContext w scalarWidth).register.Index :=
  basis (canonicalBase w scalarWidth) w scalarWidth (canonicalCount scalarWidth)
    (canonicalEmpty w scalarWidth)
    (label (canonicalBase w scalarWidth) w scalarWidth (canonicalCount scalarWidth)
      (canonicalEmpty w scalarWidth) store)

private abbrev canonicalOffset {w scalarWidth : Nat}
    (store : Store (canonicalPreparedContext w scalarWidth)) :=
  store.read (offsetRead (canonicalBase w scalarWidth) w scalarWidth
    (canonicalCount scalarWidth) (canonicalEmpty w scalarWidth))

private def canonicalPayoff {w scalarWidth : Nat} (witness : Input.Witness w scalarWidth)
    (store : Store (canonicalPreparedContext w scalarWidth)) : ℝ :=
  calibratedPayoff witness (canonicalOffset store)

private def pureBasisDensity {ctx : RuntimeCtx .quantum} {Reference : Register}
    (basisAt : Store ctx → ctx.register.Index) (store : Store ctx)
    (reference : NormalizedVector Reference) : DensityOperator (ctx.register.prod Reference) :=
  DensityOperator.ofPure
    (NormalizedVector.prodTensor (NormalizedVector.ket (basisAt store)) reference)

private def BasisContinuationBound {pre post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (continuation : Circuit (StoredWordInput.model services) pre post)
    (environment : (StoredWordInput.model services).Environment)
    (state : State pre Reference (services.HiddenState × History))
    (observed : Store post → Effect (post.register.prod Reference))
    (basisAt : Store pre → pre.register.Index) (payoff : Store pre → ℝ) : Prop :=
  ∀ record, 0 < (state.block record).mass → ∀ reference : NormalizedVector Reference,
    payoff record.1 ≤
      (continuation.effectPullback environment Reference (fun entry => observed entry.1)
        record).weight (pureBasisDensity basisAt record.1 reference)

private lemma observation_of_basis_bound {pre post : RuntimeCtx .quantum}
    {services : ClassicalOracleModel} {Reference : Register} {History : Type} [Fintype History]
    (continuation : Circuit (StoredWordInput.model services) pre post)
    (environment : (StoredWordInput.model services).Environment)
    (state : State pre Reference (services.HiddenState × History))
    (observed : Store post → Effect (post.register.prod Reference))
    (basisAt : Store pre → pre.register.Index) (payoff : Store pre → ℝ)
    (support : ∀ record label reference, label ≠ basisAt record.1 →
      (state.block record).matrix (label, reference) (label, reference) = 0)
    (born : BasisContinuationBound continuation environment state observed basisAt payoff) :
    (∑ record, (state.block record).mass * payoff record.1) ≤
      (continuation.execute environment Reference state).effectWeight
        (fun entry => observed entry.1) := by
  apply weighted_observation_of_basis continuation environment state observed basisAt payoff
    support
  intro record positive reference
  rw [Circuit.effectWeight_execute, ExecutionState.effectWeight_ofValue_decision]
  exact born record positive reference

/-- The pure-state proof obligation is indexed by the actual paid preparation record. -/
private def CanonicalBornBound {w scalarWidth : Nat} {services : ClassicalOracleModel}
    {post : RuntimeCtx .quantum} {Reference : Register} {History : Type} [Fintype History]
    (witness : Input.Witness w scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (state : State (canonicalBase w scalarWidth) Reference (services.HiddenState × History))
    (continuation : Circuit (StoredWordInput.model services)
      (canonicalPreparedContext w scalarWidth) post)
    (observed : Store post → Effect (post.register.prod Reference)) : Prop :=
  let prepared := (canonicalPreparedCode w scalarWidth services).execute
    environment Reference state
  BasisContinuationBound continuation environment prepared observed
    (canonicalBasis w scalarWidth) (canonicalPayoff witness)

/-- The W1 comparison pairs the same good input labels and the same actual observed Store. -/
private def CanonicalSameMaskBorn {w scalarWidth : Nat} {services : ClassicalOracleModel}
    {post : RuntimeCtx .quantum} {Reference : Register} {History : Type} [Fintype History]
    (witness : Input.Witness w scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (environment : (StoredWordInput.model services).Environment)
    (state : State (canonicalBase w scalarWidth) Reference (services.HiddenState × History))
    (continuation : Circuit (StoredWordInput.model services)
      (canonicalPreparedContext w scalarWidth) post)
    (observed : Store post → Effect (post.register.prod Reference)) : Prop :=
  let prepared := (canonicalPreparedCode w scalarWidth services).execute
    environment Reference state
  let problem := ECDLP.Canonical.problem witness.instanceData
  let width := scalarWidth + 4
  let steps := Sampling.windowCount width + Sampling.windowCount width
  let selected := Source.originalWindowSelected width
  let addend := fun branch step => Source.originalWindowAddend witness branch step
  letI : NeZero problem.order := ⟨problem.order_ne_zero⟩
  ∀ record, 0 < (prepared.block record).mass → ∀ reference : NormalizedVector Reference,
    let seed := witness.instanceData.basePoint.toGroupPoint ^
      (Source.rawOffsetAffineData witness (canonicalOffset record.1)).1
    let ideal := branchEffect width (groupRegister width problem seed)
      (groupLabel width problem seed) (recoverableEvent width secret.secret) Reference
    let pulled := continuation.effectPullback environment Reference
      (fun entry => observed entry.1) record
    ∃ measured : Effect ((Geometry.branchRegister width).prod Reference),
      (∀ left right : ((Geometry.branchRegister width).prod Reference).Index,
        left.1 ∈ admissibleBranches width steps selected addend seed →
        right.1 ∈ admissibleBranches width steps selected addend seed →
        measured.matrix left right = ideal.matrix left right) ∧
      measured.weight (DensityOperator.ofPure (Geometry.sourceState width reference)) =
        pulled.weight (pureBasisDensity (canonicalBasis w scalarWidth) record.1 reference)

private lemma canonical_born_bound_of_same_mask {w scalarWidth : Nat}
    {services : ClassicalOracleModel} {post : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (witness : Input.Witness w scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (environment : (StoredWordInput.model services).Environment)
    (state : State (canonicalBase w scalarWidth) Reference (services.HiddenState × History))
    (continuation : Circuit (StoredWordInput.model services)
      (canonicalPreparedContext w scalarWidth) post)
    (observed : Store post → Effect (post.register.prod Reference))
    (sameMask : CanonicalSameMaskBorn witness secret environment state continuation observed) :
    CanonicalBornBound witness environment state continuation observed := by
  dsimp only [CanonicalBornBound, BasisContinuationBound]
  intro record positive reference
  obtain ⟨measured, matrix, weight⟩ := sameMask record positive reference
  let seed := witness.instanceData.basePoint.toGroupPoint ^
    (Source.rawOffsetAffineData witness (canonicalOffset record.1)).1
  exact (Sampling.recoverablePayoff_le_weight_of_good_matrix witness secret seed reference
    measured matrix).trans_eq weight

private def canonicalPayoffMass {w scalarWidth : Nat} {services : ClassicalOracleModel}
    {Reference : Register} {History : Type} [Fintype History]
    (witness : Input.Witness w scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (state : State (canonicalBase w scalarWidth) Reference (services.HiddenState × History)) : ℝ :=
  let prepared := (canonicalPreparedCode w scalarWidth services).execute
    environment Reference state
  ∑ record, (prepared.block record).mass * canonicalPayoff witness record.1

private lemma canonical_observation_lower {w scalarWidth : Nat}
    {services : ClassicalOracleModel} {post : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (witness : Input.Witness w scalarWidth)
    (environment : (StoredWordInput.model services).Environment)
    (state : State (canonicalBase w scalarWidth) Reference (services.HiddenState × History))
    (continuation : Circuit (StoredWordInput.model services)
      (canonicalPreparedContext w scalarWidth) post)
    (observed : Store post → Effect (post.register.prod Reference))
    (born : CanonicalBornBound witness environment state continuation observed) :
    let first := canonicalPreparedCode w scalarWidth services
    let prepared := first.execute environment Reference state
    canonicalPayoffMass witness environment state ≤
      (continuation.execute environment Reference prepared).effectWeight
        (fun entry => observed entry.1) := by
  dsimp only [canonicalPayoffMass]
  let first := canonicalPreparedCode w scalarWidth services
  let prepared := first.execute environment Reference state
  have support := code_diagonal (canonicalBase w scalarWidth) w scalarWidth
    (canonicalCount scalarWidth) (canonicalEmpty w scalarWidth)
    services (Input.Context.reference .quantum w scalarWidth) environment Reference state
  have pointwise := observation_of_basis_bound
    (services := services) (Reference := Reference) (History := History × first.Path)
    continuation environment prepared observed
    (canonicalBasis w scalarWidth) (canonicalPayoff witness) support born
  exact pointwise

/-- Internal composition after a continuation proves its Born bound on the actual paid record. -/
lemma canonical_continuation_floor {w scalarWidth : Nat}
    {services : ClassicalOracleModel} {post : RuntimeCtx .quantum}
    {Reference : Register} {History : Type} [Fintype History]
    (witness : Input.Witness w scalarWidth)
    (secret : SecretInput (ECDLP.Canonical.problem witness.instanceData))
    (environment : (StoredWordInput.model services).Environment)
    (state : State (canonicalBase w scalarWidth) Reference (services.HiddenState × History))
    (continuation : Circuit (StoredWordInput.model services)
      (canonicalPreparedContext w scalarWidth) post)
    (observed : Store post → Effect (post.register.prod Reference))
    (validInput : ∀ entry, 0 < (state.block entry).mass →
      Input.valid witness (entry.1.read (Input.Context.reference .quantum w scalarWidth)))
    (large : ¬ witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff scalarWidth)
    {floor : ℝ} (bound : floor ≤ calibratedPaidMean witness)
    (sameMask : CanonicalSameMaskBorn witness secret environment state continuation observed) :
    state.mass * floor ≤
      (((canonicalPreparedCode w scalarWidth services).seq continuation).execute
        environment Reference state).effectWeight (fun entry => observed entry.1) := by
  let first := canonicalPreparedCode w scalarWidth services
  have paid : state.mass * floor ≤ canonicalPayoffMass witness environment state :=
    canonical_code_large_calibratedPayoff witness environment state validInput large bound
  have born := canonical_born_bound_of_same_mask witness secret environment state continuation
    observed sameMask
  have weight := canonical_observation_lower witness environment state continuation observed born
  rw [continuation_store_effectWeight first continuation environment state observed]
  exact paid.trans weight

end

end Factory.Prepared
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
