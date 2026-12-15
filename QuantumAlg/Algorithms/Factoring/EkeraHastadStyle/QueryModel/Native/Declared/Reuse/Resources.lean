/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset.Resources
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Projection
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources

/-! # Actual reused observation with both reset and selected classical workspace charged -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- The physical reset and original observation each contribute their actual event allowance. -/
def reuseEventBudget (N : Nat) : ResourcePool (model N) :=
  resetEventBudget N + chargedMemberEventBudget N

/-- The physical reset runs before the paid classical, quantum and readout operations. -/
def reuseDurationBudget (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  resetDurationBudget N duration + chargedMemberDuration N duration

/-- Successive reset and observation scopes reuse the same classical capacity. -/
def reuseScratchBudget (N : Nat) : SpacePool .quantum :=
  SpacePool.max (resetSpace N) (StoredOperands.compatibleSelectedScratch N)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat) (parameter : CInputRef base (ParameterShape N))

/-- The same actual path respects the combined independent event allowance. -/
lemma declaredReuse_resourcePool_le (path : (reuse base noQuantum N parameter).Path) :
    (reuse base noQuantum N parameter).resourcePool path ≤ reuseEventBudget N := by
  change (resetBank base noQuantum N).resourcePool path.1 +
    (body base noQuantum N parameter).resourcePool path.2 ≤ _
  exact add_le_add (declaredReuse_reset_resourcePool_le base noQuantum N path.1)
    (declaredSample_body_resourcePool base noQuantum N parameter path.2)

/-- Actual reset time precedes a conservative bound on the complete paid body. -/
lemma declaredReuse_depth (duration : Resource.Event (model N) → Nat)
    (path : (reuse base noQuantum N parameter).Path) :
    (reuse base noQuantum N parameter).depth duration path ≤
      (resetBank base noQuantum N).depth duration path.1 + chargedMemberDuration N duration :=
  (Circuit.depth_seq (resetBank base noQuantum N)
    (body base noQuantum N parameter) duration path.1 path.2).trans_le
    (Nat.add_le_add_left (declaredSample_body_depth base noQuantum N parameter duration path.2) _)

/-- Each actual native duration is bounded on the same complete recorded path. -/
lemma declaredReuse_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (reuse base noQuantum N parameter).Path) :
    (reuse base noQuantum N parameter).depth duration path ≤
      reuseDurationBudget N duration :=
  (declaredReuse_depth base noQuantum N parameter duration path).trans
    (Nat.add_le_add_right (declaredReuse_reset_depth_le base noQuantum N duration path.1) _)

/-- Only the original quantum member duration follows the original reset correction layer. -/
lemma declaredReuse_quantumTime_le (path : (reuse base noQuantum N parameter).Path) :
    (reuse base noQuantum N parameter).quantumTime path ≤
      resetQuantumTime N + memberDuration N Resource.Event.quantumDuration := by
  have member : StoredOperands.stageQuantumTime N =
      memberDuration N Resource.Event.quantumDuration := by
    simp only [StoredOperands.stageQuantumTime, memberDuration, DepthExpr.depthEval,
      Resource.Event.quantumDuration, Nat.mul_zero, Nat.add_zero, Nat.add_assoc]
  calc
    _ = (resetBank base noQuantum N).quantumTime path.1 +
        (body base noQuantum N parameter).quantumTime path.2 :=
      Circuit.quantumTime_seq (resetBank base noQuantum N)
        (body base noQuantum N parameter) path.1 path.2
    _ = (resetBank base noQuantum N).quantumTime path.1 +
        memberDuration N Resource.Event.quantumDuration :=
      congrArg ((resetBank base noQuantum N).quantumTime path.1 + ·)
        ((declaredSample_body_quantumTime base noQuantum N parameter path.2).trans member)
    _ ≤ _ :=
      Nat.add_le_add_right (declaredReuse_reset_quantumTime_le base noQuantum N path.1) _

/-- The largest live resident context includes whichever paid scope is active. -/
lemma declaredReuse_peakResidentSpace (path : (reuse base noQuantum N parameter).Path) :
    (reuse base noQuantum N parameter).peakResidentSpace path ≤
      reuseScratchBudget N + (Native.context base noQuantum N).residentSpace := by
  refine (Circuit.peakResidentSpace_seq (resetBank base noQuantum N)
    (body base noQuantum N parameter) path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (declaredReuse_reset_peakResidentSpace base noQuantum N path.1).trans_le
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (declaredSample_body_peakResidentSpace base noQuantum N parameter path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

/-- The same actual path counts every owned workspace in its role-aware auxiliary peak. -/
lemma declaredReuse_peakAuxiliarySpace (path : (reuse base noQuantum N parameter).Path) :
    (reuse base noQuantum N parameter).peakAuxiliarySpace path ≤
      reuseScratchBudget N + (Native.context base noQuantum N).auxiliarySpace := by
  refine (Circuit.peakAuxiliarySpace_seq (resetBank base noQuantum N)
    (body base noQuantum N parameter) path).le.trans (SpacePool.max_le ?_ ?_)
  · exact (declaredReuse_reset_peakAuxiliarySpace base noQuantum N path.1).trans_le
      (add_le_add (SpacePool.le_max_left _ _) le_rfl)
  · exact (declaredSample_body_peakAuxiliarySpace base noQuantum N parameter path.2).trans
      (add_le_add (SpacePool.le_max_right _ _) le_rfl)

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
