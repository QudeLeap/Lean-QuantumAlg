/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Domain
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Factory.Chronology.Coherent.Observation.Pair.Born.Agreement

/-! # Test states supported on two paid columns stay in the chronological input domain -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Sampling
open QuantumAlg.EllipticCurve.FullRange QuantumAlg.EllipticCurve.FullRange.FreeWidth

noncomputable section

attribute [local irreducible] Circuit.execute Circuit.pathFintype ExecutionState.effectWeight
attribute [local irreducible] windowSequenceDomain OneWindowPhase

variable {total : Nat} {ctx : RuntimeCtx .quantum} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  {window : WindowIndex total → WindowCircuit ctx operations services}
  {R : Register} {step : WindowStepState window ((Geometry.branchRegister total).prod R)}

private abbrev PairedReference (total : Nat) (R : Register) :=
  (Geometry.branchRegister total).prod R

private abbrev pairedPlace (basis : ctx.register.Index) (row : BranchIndex total R) :
    (ctx.register.prod ((Geometry.branchRegister total).prod R)).Index :=
  (basis, row)

private structure PairedScheduleData (window : WindowIndex total → WindowCircuit ctx operations
    services) (R : Register) (step : WindowStepState window
    ((Geometry.branchRegister total).prod R)) where
  domain : WindowInputDomain total ctx services ((Geometry.branchRegister total).prod R)
  outcome : WindowIndex total → Type
  finite : ∀ index, Fintype (outcome index)
  one : ∀ index (H : Type) [Fintype H]
    (state : State ctx ((Geometry.branchRegister total).prod R) (services.HiddenState × H)),
    domain index H state →
    letI := finite index
    AlignedMeasuredColumn (Outcome := outcome index) state (step index H state)
  label : BranchIndex total R → List (WindowIndex total) →
    (ctx.register.prod ((Geometry.branchRegister total).prod R)).Index
  phase : BranchIndex total R → List (WindowIndex total) → Store ctx → ℂ
  legal : List (WindowIndex total) → Store ctx → Prop
  arithmetic : ∀ index, outcome index → ℂ

variable (data : PairedScheduleData window R step) (good : Set (Branch total))

private def PairedScheduleData.columns : Prop :=
  ∀ row : BranchIndex total R, row.1 ∈ good →
    OneWindowPhase ((Geometry.branchRegister total).prod R) step data.domain
      data.outcome data.finite data.one (data.label row) (data.phase row) data.legal data.arithmetic

private def PairedScheduleData.admits : Prop :=
  ∀ left right : BranchIndex total R, left.1 ∈ good → right.1 ∈ good →
    ∀ index rest (History : Type) [Fintype History]
      (state : State ctx ((Geometry.branchRegister total).prod R) (services.HiddenState × History)),
      pairedSuffixInvariant ((Geometry.branchRegister total).prod R) (data.label left)
          (data.label right) data.legal (index :: rest) History state →
        data.domain index History state

private def PairedScheduleData.onPair :=
  PLift.up (@paired_measured_schedule_domain total ctx operations services window
    ((Geometry.branchRegister total).prod R) step data.domain data.outcome data.finite data.one)

private def PairedScheduleData.phaseFold (left right : BranchIndex total R) :=
  PLift.up (data.onPair.down (data.label left) (data.label right)
    (data.phase left) (data.phase right) data.legal data.arithmetic)

private def PairedScheduleData.pairDomain (columns : data.columns good) (safe : data.admits good)
    (left right : BranchIndex total R) (leftGood : left.1 ∈ good) (rightGood : right.1 ∈ good) :=
  let fold := data.phaseFold left right
  PLift.up (fold.down (columns left leftGood) (columns right rightGood)
    (safe left right leftGood rightGood))

variable (indices : List (WindowIndex total)) {H : Type} [Fintype H]
  (record : Store ctx × (services.HiddenState × H)) (basis : ctx.register.Index)

private def PairedScheduleData.initial : Prop :=
  ∀ row : BranchIndex total R, row.1 ∈ good →
    pairedPlace (ctx := ctx) basis row = data.label row indices ∧
      data.phase row indices record.1 = 1

private lemma move_supported_pair {K : Type} [Fintype K] {S : Register}
    {state : ExecutionState K S} {a b c d : S.Index} {allowed : K → Prop}
    (pair : SupportedPairRecords state a b allowed) (first : a = c) (last : b = d) :
    SupportedPairRecords state c d allowed := by
  cases first
  cases last
  exact pair

private lemma singleton_at_paired_labels {K : Type} [Fintype K] {S : Register}
    (record : K) (test : NormalizedVector S) (first last left right : S.Index)
    (legal : K → Prop) (present : legal record)
    (supported : TestSupportedOnPair test first last) (a : first = left) (b : last = right) :
    SupportedPairRecords
      (@ExecutionState.ofValue K _ S (Classical.decEq K) record (DensityOperator.ofPure test))
      left right legal :=
  move_supported_pair
    (supported_singleton_pair_records (Classical.decEq K) record test first last legal
      present supported) a b

private def PairedScheduleData.atLabels
    (present : data.legal indices record.1)
    (left right : BranchIndex total R)
    (test : NormalizedVector (ctx.register.prod ((Geometry.branchRegister total).prod R))) :=
  let start := pairedPlace (ctx := ctx) (total := total) (R := R) basis
  PLift.up (@singleton_at_paired_labels (Store ctx × (services.HiddenState × H)) _
    (ctx.register.prod ((Geometry.branchRegister total).prod R)) record test
    (start left) (start right) (data.label left indices) (data.label right indices)
    (fun entry => data.legal indices entry.1) present)

private def PairedScheduleData.arrival
    (initial : data.initial good indices record basis) (present : data.legal indices record.1)
    (left right : BranchIndex total R) (leftGood : left.1 ∈ good) (rightGood : right.1 ∈ good)
    (test : NormalizedVector (ctx.register.prod ((Geometry.branchRegister total).prod R)))
    (supported : TestSupportedOnPair test (pairedPlace (ctx := ctx) basis left)
      (pairedPlace (ctx := ctx) basis right)) :=
  let pair := @PairedScheduleData.atLabels total ctx operations services window R step data
    indices H _ record basis present left right test
  PLift.up (pair.down supported (initial left leftGood).1 (initial right rightGood).1)

end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
