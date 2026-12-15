/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Shared.Multiplication
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Program
import all QuantumAlg.Core.Execution.Circuit.Associativity
import all QuantumAlg.Core.Execution.Circuit.OperationalEquiv
import all QuantumAlg.Core.Execution.Circuit.History
import all QuantumAlg.Core.Execution.Reference.ClassicalTag.Operations

/-!
# The actual common Sparse Point chronology

Every actual query, measured Call, native Unit path and complete old record
is retained. Exact matrix replacement is separate from regrouping identical
instructions. The initial original Seed and digit Hadamards occur once.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.WindowProgramData
noncomputable section
open Execution

/-- The true inverse bijection on a complete Hidden/old-History/new-path record. -/
private def transportHistory {Hidden Old Source Target : Type}
    (paths : Source ≃ Target) (history : Hidden × (Old × Target)) :
    Hidden × (Old × Source) :=
  (history.1, (history.2.1, paths.symm history.2.2))

private lemma transportHistory_eq {Hidden Old Source Target : Type}
    (paths : Source ≃ Target) :
    transportHistory (Hidden := Hidden) (Old := Old) paths =
      (fun history => (history.1, (history.2.1, paths.symm history.2.2))) := rfl

private lemma transportHistory_comp {Hidden Old First Middle Last : Type}
    (first : First ≃ Middle) (second : Middle ≃ Last) :
    (transportHistory (Hidden := Hidden) (Old := Old) first) ∘ transportHistory second =
      transportHistory (first.trans second) := by
  funext history
  rcases history with ⟨hidden, old, path⟩
  rfl

private lemma transportHistory_refl {Hidden Old Path : Type} :
    transportHistory (Hidden := Hidden) (Old := Old) (Equiv.refl Path) = _root_.id := by
  funext history
  rcases history with ⟨hidden, old, path⟩
  rfl

private lemma map_transportHistory_refl {ctx : RuntimeCtx .quantum} {Reference : Register}
    {Hidden Old Path : Type} [Fintype Hidden] [Fintype Old] [Fintype Path]
    (state : State ctx Reference (Hidden × (Old × Path))) :
    state.mapHistory (transportHistory (Equiv.refl Path)) = state := by
  rw [transportHistory_refl]
  exact Circuit.OperationalEquiv.mapHistory_id state

private lemma mapHistory_of_function_eq_id {kind : ProblemKind}
    {ctx : RuntimeCtx kind} {Reference : Register} {H : Type} [Fintype H]
    (state : State ctx Reference H) {relabel : H → H}
    (same : relabel = _root_.id) : state.mapHistory relabel = state := by
  rw [same]
  exact Circuit.OperationalEquiv.mapHistory_id state

private lemma execute_prepend_transport {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (initial source target : Circuit (Call.Control.model services) ctx ctx false)
    (paths : source.Path ≃ target.Path)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (same : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (services.HiddenState × H)),
      source.execute environment Reference state =
        (target.execute environment Reference state).mapHistory
          (transportHistory paths))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (initial.seq source).execute environment Reference state =
      ((initial.seq target).execute environment Reference state).mapHistory
        (transportHistory ((Equiv.refl initial.Path).prodCongr paths)) := by
  have changed := same (initial.execute environment Reference state)
  simp only [Circuit.execute_seq]
  rw [changed]
  simp only [State.mapHistory_comp, Function.comp_def]
  rfl

private lemma execute_append_transport {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (source target suffix : Circuit (Call.Control.model services) ctx ctx false)
    (paths : source.Path ≃ target.Path)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (same : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (services.HiddenState × H)),
      source.execute environment Reference state =
        (target.execute environment Reference state).mapHistory
          (transportHistory paths))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (source.seq suffix).execute environment Reference state =
      ((target.seq suffix).execute environment Reference state).mapHistory
        (transportHistory (paths.prodCongr (Equiv.refl suffix.Path))) := by
  have changed := same state
  simp only [Circuit.execute_seq]
  rw [changed]
  simp only [transportHistory_eq]
  rw [Circuit.execute_mapHistory suffix environment Reference
    (target.execute environment Reference state)
    (fun history : History × target.Path => (history.1, paths.symm history.2))]
  simp only [State.mapHistory_comp, Function.comp_def]
  rfl

private lemma execute_transported_trans {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (source middle target : Circuit (Call.Control.model services) ctx ctx false)
    (firstPaths : source.Path ≃ middle.Path) (secondPaths : middle.Path ≃ target.Path)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (first : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (services.HiddenState × H)),
      source.execute environment Reference state =
        (middle.execute environment Reference state).mapHistory
          (transportHistory firstPaths))
    (second : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (services.HiddenState × H)),
      middle.execute environment Reference state =
        (target.execute environment Reference state).mapHistory
          (transportHistory secondPaths))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    source.execute environment Reference state =
      (target.execute environment Reference state).mapHistory
        (transportHistory (firstPaths.trans secondPaths)) := by
  have carried := congrArg
    (fun output : State ctx Reference (services.HiddenState × (History × middle.Path)) =>
      output.mapHistory (transportHistory firstPaths)) (second state)
  have flattened := State.mapHistory_comp (target.execute environment Reference state)
    (transportHistory secondPaths) (transportHistory firstPaths)
  have composed := congrArg
    (fun labels : services.HiddenState × (History × target.Path) →
        services.HiddenState × (History × source.Path) =>
      (target.execute environment Reference state).mapHistory labels)
    (transportHistory_comp (Hidden := services.HiddenState) (Old := History)
      firstPaths secondPaths)
  exact (first state).trans (carried.trans (flattened.trans composed))

private lemma execute_sequence_transport {ctx : RuntimeCtx .quantum}
    {services : ClassicalOracleModel}
    (first changedFirst second changedSecond : Circuit (Call.Control.model services) ctx ctx false)
    (firstPaths : first.Path ≃ changedFirst.Path) (secondPaths : second.Path ≃ changedSecond.Path)
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    (firstLaw : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (services.HiddenState × H)),
      first.execute environment Reference state =
        (changedFirst.execute environment Reference state).mapHistory
          (transportHistory firstPaths))
    (secondLaw : ∀ {H : Type} [Fintype H]
      (state : State ctx Reference (services.HiddenState × H)),
      second.execute environment Reference state =
        (changedSecond.execute environment Reference state).mapHistory
          (transportHistory secondPaths))
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (first.seq second).execute environment Reference state =
      ((changedFirst.seq changedSecond).execute environment Reference state).mapHistory
        (transportHistory (firstPaths.prodCongr secondPaths)) := by
  have combined := execute_transported_trans
    (first.seq second) (changedFirst.seq second) (changedFirst.seq changedSecond)
    (firstPaths.prodCongr (Equiv.refl second.Path))
    ((Equiv.refl changedFirst.Path).prodCongr secondPaths) environment Reference
    (by
      intro H finite next
      exact execute_append_transport first changedFirst second firstPaths
        environment Reference firstLaw next)
    (by
      intro H finite next
      exact execute_prepend_transport changedFirst second changedSecond secondPaths
        environment Reference secondLaw next) state
  exact combined

variable {params : Arithmetic.Sparse.Parameters} {capacity highRemaining lowWidth : Nat}
  {ctx : RuntimeCtx .quantum} {bounded : highRemaining + lowWidth ≤ 15}
  (data : WindowProgramData params capacity highRemaining lowWidth ctx bounded)
  {services : ClassicalOracleModel}

private def pointQueryPair : Circuit (Call.Control.model services) ctx ctx false :=
  (data.source.code params data.physical.within (services := services) 0).seq
    (data.source.code params data.physical.within (services := services) 1)

private def pointForwardEnable : Circuit (Call.Control.model services) ctx ctx false :=
  nativeUnitCode data.forwardClearNative

private def pointInverseEnable : Circuit (Call.Control.model services) ctx ctx false :=
  nativeUnitCode data.inverseClearNative

private def pointDivision : Circuit (Call.Control.model services) ctx ctx false :=
  data.physical.code (services := services) .division

private def oldPointFirst : Circuit (Call.Control.model services) ctx ctx false :=
  data.source.clearedDivisionCode data.physical (services := services)

private def commonPointFirst : Circuit (Call.Control.model services) ctx ctx false :=
  (data.pointQueryPair (services := services)).seq
    ((data.pointForwardEnable (services := services)).seq
      ((data.pointDivision (services := services)).seq
        (data.pointInverseEnable (services := services))))

/-- Regroup only the unchanged original first query pair, division and inverse clear. -/
private def pointFirstReassociation : Circuit.OperationalEquiv
    (data.oldPointFirst (services := services))
    (data.commonPointFirst (services := services)) := by
  let final := Circuit.seqAssocOperationalEquiv
    ((data.pointQueryPair (services := services)).seq
      (data.pointForwardEnable (services := services)))
    (data.pointDivision (services := services)) (data.pointInverseEnable (services := services))
  let initial := Circuit.seqAssocOperationalEquiv (data.pointQueryPair (services := services))
    (data.pointForwardEnable (services := services))
    ((data.pointDivision (services := services)).seq
      (data.pointInverseEnable (services := services)))
  exact final.trans initial

private def oldPointMultiply : Circuit (Call.Control.model services) ctx ctx false :=
  (data.literalMultiplicationQuery (services := services)).seq
    (data.multiplicationSuffixCode (services := services))

private def commonPointMultiply : Circuit (Call.Control.model services) ctx ctx false :=
  (data.commonChainChildren (services := services)).multiply

/-- The original measured multiplication and all native paths have the accepted actual bijection. -/
private def pointMultiplyPaths :
    (data.oldPointMultiply (services := services)).Path ≃
      (data.commonPointMultiply (services := services)).Path :=
  (data.commonMultiplicationReassociation (services := services)).path

private def oldPointReflect : Circuit (Call.Control.model services) ctx ctx false :=
  data.fourthReflectionCode (services := services)

private def commonPointReflect : Circuit (Call.Control.model services) ctx ctx false :=
  (data.commonChainChildren (services := services)).reflection

private def pointFinish : Circuit (Call.Control.model services) ctx ctx false :=
  data.finalQueriesCode (services := services)

private def oldGroupedPoint : Circuit (Call.Control.model services) ctx ctx false :=
  (data.oldPointFirst (services := services)).seq
    ((data.oldPointMultiply (services := services)).seq
      ((data.oldPointReflect (services := services)).seq (data.pointFinish (services := services))))

private def commonGroupedPoint : Circuit (Call.Control.model services) ctx ctx false :=
  (data.commonPointFirst (services := services)).seq
    ((data.commonPointMultiply (services := services)).seq
      ((data.commonPointReflect (services := services)).seq
        (data.pointFinish (services := services))))

/-- The original complete Point is regrouped without changing any actual child. -/
private def literalPointReassociation : Circuit.OperationalEquiv
    (data.completePointCode (services := services))
    (data.oldGroupedPoint (services := services)) := by
  let first := data.oldPointFirst (services := services)
  let query := data.literalMultiplicationQuery (services := services)
  let product := data.multiplicationSuffixCode (services := services)
  let tail := (data.oldPointReflect (services := services)).seq
    (data.pointFinish (services := services))
  let withinPrefix := (Circuit.seqAssocOperationalEquiv first query product).append tail
  exact withinPrefix.trans (Circuit.seqAssocOperationalEquiv first (query.seq product) tail)

/-- The actual common Chain has exactly one original Seed and one digit-Hadamard section. -/
private def seededCommonPointReassociation : Circuit.OperationalEquiv
    (data.commonChainCode (services := services))
    ((data.sharedChainSeedCode (services := services)).seq
      (data.commonGroupedPoint (services := services))) := by
  let pair := data.pointQueryPair (services := services)
  let division := (data.commonChainChildren (services := services)).divide
  let rest := (data.commonPointMultiply (services := services)).seq
    ((data.commonPointReflect (services := services)).seq (data.pointFinish (services := services)))
  let outward := Circuit.seqAssocOperationalEquiv
    (data.sharedChainSeedCode (services := services)) pair (division.seq rest)
  let inward := Circuit.OperationalEquiv.prepend
    (data.sharedChainSeedCode (services := services))
    (Circuit.seqAssocOperationalEquiv pair division rest).symm
  exact outward.trans inward

private def pointQueryThree : Circuit (Call.Control.model services) ctx ctx false :=
  data.source.code params data.physical.within (services := services) 3

private def pointClearNormal : Circuit (Call.Control.model services) ctx ctx false :=
  nativeUnitCode data.inverseNormalNative

private def pointNativeReflect : Circuit (Call.Control.model services) ctx ctx false :=
  Reflection.Sparse.code params data.physical.within (services := services) data.physical

private def pointReflectPaths :
    (data.oldPointReflect (services := services)).Path ≃
      (data.commonPointReflect (services := services)).Path := Equiv.refl _

private lemma pointReflect_back_id {History : Type} :
    transportHistory (Hidden := services.HiddenState) (Old := History)
      (data.pointReflectPaths (services := services)) = _root_.id := by
  funext history
  rcases history with ⟨hidden, old, path⟩
  rfl

private lemma point_reflection_inverse_execute
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (show State ctx Reference (services.HiddenState × (History ×
      ((data.pointQueryThree (services := services)).Path ×
        (Unit × (Unit × (Unit × Unit)))))) from
      (data.commonPointReflect (services := services)).execute environment Reference state) =
    (show State ctx Reference (services.HiddenState × (History ×
      ((data.pointQueryThree (services := services)).Path ×
        (Unit × (Unit × (Unit × Unit)))))) from
      (data.oldPointReflect (services := services)).execute environment Reference state) := by
  exact prefix_three_clear_matrix (ctx := ctx) (services := services)
    (data.pointQueryThree (services := services))
    (data.pointForwardEnable (services := services))
    (data.pointClearNormal (services := services))
    (data.pointNativeReflect (services := services)) data.inverseClearNative
    data.forwardClearNative environment (data.clearNative_matrix environment.quantum)
    Reference state

private lemma pointReflect_back_canonical_id {History : Type} :
    (transportHistory (data.pointReflectPaths (services := services)) :
      services.HiddenState × (History ×
        ((data.pointQueryThree (services := services)).Path ×
          (Unit × (Unit × (Unit × Unit))))) →
      services.HiddenState × (History ×
        ((data.pointQueryThree (services := services)).Path ×
          (Unit × (Unit × (Unit × Unit)))))) = _root_.id := by
  funext history
  rcases history with ⟨hidden, old, path⟩
  rfl

/-- Relabel the complete actual reflection history without unfolding an execution term. -/
private lemma point_reflection_map_record
    (Reference : Register) {History : Type} [Fintype History]
    (output : State ctx Reference (services.HiddenState × (History ×
      ((data.pointQueryThree (services := services)).Path ×
        (Unit × (Unit × (Unit × Unit))))))) :
    output.mapHistory
      (K := services.HiddenState × (History ×
        ((data.pointQueryThree (services := services)).Path ×
          (Unit × (Unit × (Unit × Unit))))))
      (transportHistory (data.pointReflectPaths (services := services))) = output := by
  have actual := mapHistory_of_function_eq_id output
    (data.pointReflect_back_canonical_id (services := services) (History := History))
  exact actual

private lemma point_reflection_transport
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.oldPointReflect (services := services)).execute environment Reference state =
      ((data.commonPointReflect (services := services)).execute
        environment Reference state).mapHistory
        (transportHistory (data.pointReflectPaths (services := services))) := by
  have native := (data.point_reflection_inverse_execute environment Reference state).symm
  refine native.trans ?_
  have record := data.point_reflection_map_record (services := services) Reference
    (show State ctx Reference (services.HiddenState × (History ×
      ((data.pointQueryThree (services := services)).Path ×
        (Unit × (Unit × (Unit × Unit)))))) from
      (data.commonPointReflect (services := services)).execute environment Reference state)
  exact record.symm

private lemma point_multiplication_transport
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.oldPointMultiply (services := services)).execute environment Reference state =
      ((data.commonPointMultiply (services := services)).execute
        environment Reference state).mapHistory
        (transportHistory (data.pointMultiplyPaths (services := services))) := by
  exact (data.common_multiplication_execute environment Reference state).symm

private def oldPointTail : Circuit (Call.Control.model services) ctx ctx false :=
  (data.oldPointReflect (services := services)).seq (data.pointFinish (services := services))

private def commonPointTail : Circuit (Call.Control.model services) ctx ctx false :=
  (data.commonPointReflect (services := services)).seq (data.pointFinish (services := services))

private def pointTailPaths : (data.oldPointTail (services := services)).Path ≃
    (data.commonPointTail (services := services)).Path :=
  (data.pointReflectPaths (services := services)).prodCongr
    (Equiv.refl (data.pointFinish (services := services)).Path)

private lemma point_tail_transport
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.oldPointTail (services := services)).execute environment Reference state =
      ((data.commonPointTail (services := services)).execute environment Reference state).mapHistory
        (transportHistory (data.pointTailPaths (services := services))) := by
  exact execute_sequence_transport
    (data.oldPointReflect (services := services)) (data.commonPointReflect (services := services))
    (data.pointFinish (services := services)) (data.pointFinish (services := services))
    (data.pointReflectPaths (services := services))
    (Equiv.refl (data.pointFinish (services := services)).Path) environment Reference
    (data.point_reflection_transport environment Reference)
    ((Circuit.OperationalEquiv.refl (data.pointFinish (services := services))).execute
      environment Reference) state

private def oldPointAfterDivision : Circuit (Call.Control.model services) ctx ctx false :=
  (data.oldPointMultiply (services := services)).seq (data.oldPointTail (services := services))

private def commonPointAfterDivision : Circuit (Call.Control.model services) ctx ctx false :=
  (data.commonPointMultiply (services := services)).seq
    (data.commonPointTail (services := services))

private def pointAfterDivisionPaths :
    (data.oldPointAfterDivision (services := services)).Path ≃
      (data.commonPointAfterDivision (services := services)).Path :=
  (data.pointMultiplyPaths (services := services)).prodCongr
    (data.pointTailPaths (services := services))

private lemma point_after_division_transport
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.oldPointAfterDivision (services := services)).execute environment Reference state =
      ((data.commonPointAfterDivision (services := services)).execute
        environment Reference state).mapHistory
        (transportHistory (data.pointAfterDivisionPaths (services := services))) := by
  exact execute_sequence_transport
    (data.oldPointMultiply (services := services)) (data.commonPointMultiply (services := services))
    (data.oldPointTail (services := services)) (data.commonPointTail (services := services))
    (data.pointMultiplyPaths (services := services))
    (data.pointTailPaths (services := services)) environment Reference
    (data.point_multiplication_transport environment Reference)
    (data.point_tail_transport environment Reference) state

private def groupedPointPaths : (data.oldGroupedPoint (services := services)).Path ≃
    (data.commonGroupedPoint (services := services)).Path :=
  (data.pointFirstReassociation (services := services)).path.prodCongr
    (data.pointAfterDivisionPaths (services := services))

private lemma grouped_point_transport
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.oldGroupedPoint (services := services)).execute environment Reference state =
      ((data.commonGroupedPoint (services := services)).execute
        environment Reference state).mapHistory
        (transportHistory (data.groupedPointPaths (services := services))) := by
  exact execute_sequence_transport
    (data.oldPointFirst (services := services)) (data.commonPointFirst (services := services))
    (data.oldPointAfterDivision (services := services))
    (data.commonPointAfterDivision (services := services))
    (data.pointFirstReassociation (services := services)).path
    (data.pointAfterDivisionPaths (services := services)) environment Reference
    ((data.pointFirstReassociation (services := services)).execute environment Reference)
    (data.point_after_division_transport environment Reference) state

/-- Every actual native and measured Point record has its true full bijective history. -/
def commonPointPaths : (data.completePointCode (services := services)).Path ≃
    (data.commonGroupedPoint (services := services)).Path :=
  (data.literalPointReassociation (services := services)).path.trans
    (data.groupedPointPaths (services := services))

/-- The complete original actual Point and common inverse-clear Point retain
the whole joint state. -/
lemma literal_point_common_execute
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.completePointCode (services := services)).execute environment Reference state =
      ((data.commonGroupedPoint (services := services)).execute
        environment Reference state).mapHistory
        (transportHistory (data.commonPointPaths (services := services))) := by
  exact execute_transported_trans
    (data.completePointCode (services := services)) (data.oldGroupedPoint (services := services))
    (data.commonGroupedPoint (services := services))
    (data.literalPointReassociation (services := services)).path
    (data.groupedPointPaths (services := services)) environment Reference
    ((data.literalPointReassociation (services := services)).execute environment Reference)
    (data.grouped_point_transport environment Reference) state

private def originalSeededPointCode : Circuit (Call.Control.model services) ctx ctx false :=
  (data.sharedChainSeedCode (services := services)).seq
    (data.completePointCode (services := services))

/-- Exactly one original Seed/digitH precedes the same complete six-query Point. -/
def seededPointPaths : (data.originalSeededPointCode (services := services)).Path ≃
    (data.commonChainCode (services := services)).Path :=
  ((Equiv.refl (data.sharedChainSeedCode (services := services)).Path).prodCongr
    (data.commonPointPaths (services := services))).trans
      (data.seededCommonPointReassociation (services := services)).path.symm

/-- The actual common Chain consumes the same one-time original Seed and digit Hadamards. -/
lemma seeded_point_common_execute
    (environment : (Call.Control.model services).Environment) (Reference : Register)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History)) :
    (data.originalSeededPointCode (services := services)).execute environment Reference state =
      ((data.commonChainCode (services := services)).execute environment Reference state).mapHistory
        (transportHistory (data.seededPointPaths (services := services))) := by
  exact execute_transported_trans
    (data.originalSeededPointCode (services := services))
    ((data.sharedChainSeedCode (services := services)).seq
      (data.commonGroupedPoint (services := services)))
    (data.commonChainCode (services := services))
    ((Equiv.refl (data.sharedChainSeedCode (services := services)).Path).prodCongr
      (data.commonPointPaths (services := services)))
    (data.seededCommonPointReassociation (services := services)).path.symm
    environment Reference
    (by
      intro H finite next
      exact execute_prepend_transport (data.sharedChainSeedCode (services := services))
        (data.completePointCode (services := services))
        (data.commonGroupedPoint (services := services))
        (data.commonPointPaths (services := services)) environment Reference
        (data.literal_point_common_execute environment Reference) next)
    ((data.seededCommonPointReassociation (services := services)).symm.execute
      environment Reference) state

end
end Query.Sparse.Source.WindowProgramData
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
