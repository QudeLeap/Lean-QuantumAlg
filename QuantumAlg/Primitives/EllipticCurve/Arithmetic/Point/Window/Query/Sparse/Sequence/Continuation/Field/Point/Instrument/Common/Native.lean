/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/
module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.SeedH

/-! # Actual full Point native matrices in the complete common history -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
open Execution
noncomputable section
namespace Query.Sparse.Source
/-- The value fields determine a Seed/H source, with proof irrelevance for its width bound. -/
private lemma seedH_sources_eq {params : Arithmetic.Sparse.Parameters} {capacity : Nat}
    {ctx : RuntimeCtx .quantum} {services : ClassicalOracleModel} {Reference : Register}
    {History : Type} [Fintype History]
    (left right : SeedHExecutionSource params capacity ctx services Reference History)
    (samePhysical : left.physical = right.physical) (sameStream : left.stream = right.stream)
    (sameWidth : left.width = right.width) (sameEnvironment : left.environment = right.environment)
    (sameState : left.state = right.state) :
    left = right := by
  cases left with
  | mk leftPhysical leftStream leftWidth _leftBound leftEnvironment leftState =>
    cases right with
    | mk rightPhysical rightStream rightWidth _rightBound rightEnvironment rightState =>
      change leftPhysical = rightPhysical at samePhysical
      change leftStream = rightStream at sameStream
      change leftWidth = rightWidth at sameWidth
      change leftEnvironment = rightEnvironment at sameEnvironment
      change leftState = rightState at sameState
      subst rightPhysical
      subst rightStream
      subst rightWidth
      subst rightEnvironment
      subst rightState
      rfl

/-- Identify two matrix views through their pointwise projections and the exact execution law. -/
private lemma matrix_families_eq_of_pointwise {Record Operator : Type*}
    {before after native original : Record → Operator}
    (same : after = before)
    (nativeAt : ∀ record, native record = after record)
    (originalAt : ∀ record, original record = before record) :
    native = original := by
  exact funext fun record =>
    (nativeAt record).trans ((congrFun same record).trans (originalAt record).symm)

section
variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel} {Reference : Register} {History : Type}
  [historyFinite : Fintype History]
  (source : SeedHExecutionSource params capacity ctx services Reference History)

/-- The complete matrices of the actual common execution from the original prepared source. -/
private def pointSeedHCommonActualBlocks :=
  fun record => (((data.commonChainCode (services := services)).execute source.environment
    Reference source.state).block record).matrix

/-- Build the canonical Seed/H source on the original environment and full input state. -/
private def pointSeedHCanonicalSource
    (environment : (Call.Control.model services).Environment)
    (state : State ctx Reference (services.HiddenState × History)) :
    SeedHExecutionSource params capacity ctx services Reference History :=
  @SeedHExecutionSource.ofData params capacity ctx services Reference History historyFinite
    data.physical data.physical.stream (highRemaining + lowWidth) bounded environment state

section
variable (environment : (Call.Control.model services).Environment)
  (state : State ctx Reference (services.HiddenState × History))

private lemma pointSeedHCanonical_physical :
    (pointSeedHCanonicalSource data (Reference := Reference) environment state).physical =
      data.physical := rfl

private lemma pointSeedHCanonical_stream :
    (pointSeedHCanonicalSource data (Reference := Reference) environment state).stream =
      data.source.stream := rfl

private lemma pointSeedHCanonical_width :
    (pointSeedHCanonicalSource data (Reference := Reference) environment state).width =
      Nat.add data.source.highRemaining data.source.lowWidth := rfl

private lemma pointSeedHCanonical_environment :
    (pointSeedHCanonicalSource data (Reference := Reference) environment state).environment =
      environment := rfl

private lemma pointSeedHCanonical_state :
    (pointSeedHCanonicalSource data (Reference := Reference) environment state).state =
      state := rfl

/-- Assemble the checked projection equalities on the original environment and state. -/
private lemma pointSeedHCanonical_fields_at :
    let canonical := pointSeedHCanonicalSource data (Reference := Reference) environment state
    canonical.physical = data.physical ∧
      canonical.stream = data.source.stream ∧
      canonical.width = Nat.add data.source.highRemaining data.source.lowWidth ∧
      canonical.environment = environment ∧
      canonical.state = state := by
  intro canonical
  have physical := pointSeedHCanonical_physical data (Reference := Reference) environment state
  have stream := pointSeedHCanonical_stream data (Reference := Reference) environment state
  have width := pointSeedHCanonical_width data (Reference := Reference) environment state
  have environmentEq := pointSeedHCanonical_environment data (Reference := Reference)
    environment state
  have stateEq := pointSeedHCanonical_state data (Reference := Reference) environment state
  constructor
  · exact physical
  · constructor
    · exact stream
    · constructor
      · exact width
      · exact ⟨environmentEq, stateEq⟩

end

/-- The canonical representative retains the original allocation and input state. -/
private lemma pointSeedHCanonical_fields :
    let canonical := pointSeedHCanonicalSource data (Reference := Reference)
      source.environment source.state
    canonical.physical = data.physical ∧
      canonical.stream = data.source.stream ∧
      canonical.width = Nat.add data.source.highRemaining data.source.lowWidth ∧
      canonical.environment = source.environment ∧
      canonical.state = source.state :=
  pointSeedHCanonical_fields_at data (Reference := Reference) source.environment source.state

/-- Compare the original source with its canonical representative using the exact field laws. -/
private lemma point_seedH_source_eq_canonical
    (samePhysical : source.physical = data.physical)
    (sameStream : source.stream = data.source.stream)
    (sameWidth : source.width = data.source.highRemaining + data.source.lowWidth) :
    source = pointSeedHCanonicalSource data (Reference := Reference)
      source.environment source.state := by
  let canonical := pointSeedHCanonicalSource data (Reference := Reference)
    source.environment source.state
  have canonicalFields := pointSeedHCanonical_fields data source
  rcases canonicalFields with ⟨physical, stream, width, environment, state⟩
  have matchingPhysical := samePhysical.trans physical.symm
  have matchingStream := sameStream.trans stream.symm
  have matchingWidth := sameWidth.trans width.symm
  exact seedH_sources_eq source canonical matchingPhysical matchingStream matchingWidth
    environment.symm state.symm

private def pointSeedHActualExecution :=
  (source.withSuffix (data.completePointCode (services := services))).execute
    source.environment Reference source.state

private def pointSeedHCommonExecution :=
  (data.commonChainCode (services := services)).execute source.environment Reference source.state

private def pointSeedHNativeHistoryBack (History : Type) :=
  WindowProgramData.historyBack (Hidden := services.HiddenState) (History := History)
    (pointWindowSuffixCommonPaths data (services := services))

private abbrev PointSeedHCommonRecord (History : Type) :=
  Store ctx × (services.HiddenState × (History × (data.commonChainCode
    (services := services)).Path))

/-- The common view observes the actual executed matrix at the same complete record. -/
private lemma pointSeedHCommon_matrix_at
    (returned : PointSeedHCommonRecord data (services := services) History) :
    pointSeedHCommonActualBlocks data source returned =
      ((pointSeedHCommonExecution data source).block returned).matrix := rfl

/-- The suffix view observes the original executed matrix at the exact inverse record. -/
private lemma pointSeedHSuffix_matrix_at
    (returned : PointSeedHCommonRecord data (services := services) History) :
    pointWindowCommonMatrices data Reference History (pointSeedHActualBlocks data source)
      returned =
      ((pointSeedHActualExecution data source).block
        (returned.1, pointSeedHNativeHistoryBack data (services := services)
          History returned.2)).matrix := rfl

/-- The two original matrix families agree on complete common records. -/
private def PointSeedHCommonNativeAgreement : Prop :=
  pointSeedHCommonActualBlocks data source =
    pointWindowCommonMatrices data Reference History (pointSeedHActualBlocks data source)

/-- Use the canonical Seed/H execution law on the complete original history. -/
private lemma point_seedH_canonical_common_native_blocks
    (environment : (Call.Control.model services).Environment)
    (state : State ctx Reference (services.HiddenState × History)) :
    PointSeedHCommonNativeAgreement data
      (pointSeedHCanonicalSource data (Reference := Reference) environment state) := by
  let canonical := pointSeedHCanonicalSource data (Reference := Reference) environment state
  let before := pointSeedHActualExecution data canonical
  let after := pointSeedHCommonExecution data canonical
  let back := pointSeedHNativeHistoryBack data (services := services) History
  have execution := point_window_seedH_common_execute data environment Reference state
  have same : before = after.mapHistory back := execution
  have matrices := WindowProgramData.blocks_of_history_equiv before after back same
  have nativeAt := pointSeedHCommon_matrix_at data canonical
  have originalAt := pointSeedHSuffix_matrix_at data canonical
  unfold PointSeedHCommonNativeAgreement
  exact matrix_families_eq_of_pointwise matrices nativeAt originalAt

/-- Preserve every complete common record when reading the original actual suffix matrices. -/
private lemma point_seedH_common_native_blocks
    (samePhysical : source.physical = data.physical)
    (sameStream : source.stream = data.source.stream)
    (sameWidth : source.width = data.source.highRemaining + data.source.lowWidth) :
    pointSeedHCommonActualBlocks data source =
      pointWindowCommonMatrices data Reference History (pointSeedHActualBlocks data source) := by
  let canonical := pointSeedHCanonicalSource data (Reference := Reference)
    source.environment source.state
  have sameSource : source = canonical :=
    point_seedH_source_eq_canonical data source samePhysical sameStream sameWidth
  have canonicalBlocks : PointSeedHCommonNativeAgreement data canonical :=
    point_seedH_canonical_common_native_blocks data (Reference := Reference)
      source.environment source.state
  have sameGoal := congrArg (PointSeedHCommonNativeAgreement data) sameSource
  exact sameGoal.mpr canonicalBlocks

end
end Query.Sparse.Source
end
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
