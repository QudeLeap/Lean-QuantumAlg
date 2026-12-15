/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Endpoint
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Batch.Complete.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Retry.Finite.Space

/-! # Original fixed living capacity of the actual full borrowed-modulus run -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution ClassicalRoutines.FirstAccepted.Direct

noncomputable section

private lemma resetSpace_le_completeScratch (N : Nat) :
    resetSpace N ≤ Batch.Recovery.scratchSpace N :=
  (SpacePool.le_max_right
    (ShorStyle.Canonical.Sampler.Program.additionalSpace .quantum (modulusBits N)) _).trans
    (SpacePool.le_max_left (Batch.scratchSpace N) (Batch.Recovery.recoverySpace N))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1))) (input : Input N)

private abbrev positiveResidentCap : SpacePool .quantum :=
  Retry.additionalSpace N + base.residentSpace

private lemma finalReset_resident_le (path : (finalReset base noQuantum N).Path) :
    (finalReset base noQuantum N).peakResidentSpace path ≤ positiveResidentCap base N := by
  let caller := Retry.callerContext base N
  let callerEmpty := Retry.caller_empty base noQuantum N
  have peak := declaredReuse_reset_peakResidentSpace (Batch.storageContext caller N)
    (Batch.storage_empty caller callerEmpty N) N path
  change (finalReset base noQuantum N).peakResidentSpace path =
    resetSpace N + (Retry.context base noQuantum N).residentSpace at peak
  rw [peak, Retry.declaredRetry_context_residentSpace]
  refine (add_le_add (resetSpace_le_completeScratch N) le_rfl).trans_eq ?_
  unfold positiveResidentCap Retry.additionalSpace Batch.Recovery.additionalSpace
  ac_rfl

private lemma selected_resident_le (path : (Retry.select base noQuantum N).Path) :
    (Retry.select base noQuantum N).peakResidentSpace path ≤ positiveResidentCap base N :=
  (Optional.into_resident_le (model := model N)
    (.storage (Retry.factorRef base noQuantum N).toCStorageRef)
    (Retry.selectionRefs base noQuantum N) path).trans
      (Retry.context_resident_allowance base noQuantum N)

private lemma packed_resident_le (path : (Retry.pack base noQuantum N).Path) :
    (Retry.pack base noQuantum N).peakResidentSpace path ≤ positiveResidentCap base N :=
  (SpacePool.max_zero _).trans_le (Retry.context_resident_allowance base noQuantum N)

include input in
private lemma firstCompleted_resident_le (path : (firstCompleted base noQuantum N modulus).Path) :
    (firstCompleted base noQuantum N modulus).peakResidentSpace path ≤
      positiveResidentCap base N := by
  have sampled := (initialBatch_resident_le (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input
      path.1.1.2.1).trans_eq (Retry.recovery_resident_allowance base N)
  have allocated := (Retry.slots_peak_resident base N path.1.1.1).trans
    (Retry.caller_resident_allowance base N)
  have select := selected_resident_le base noQuantum N path.1.1.2.2
  have pack := packed_resident_le base noQuantum N path.1.2
  have reset := finalReset_resident_le base noQuantum N path.2
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ reset)
  refine (Circuit.peakResidentSpace_seq _ _ path.1).le.trans (SpacePool.max_le ?_ pack)
  refine (Circuit.peakResidentSpace_seq _ _ path.1.1).le.trans (SpacePool.max_le allocated ?_)
  exact (Circuit.peakResidentSpace_seq _ _ path.1.1.2).le.trans (SpacePool.max_le sampled select)

include input in
private lemma nextCompleted_resident_le (path : (nextCompleted base noQuantum N modulus).Path) :
    (nextCompleted base noQuantum N modulus).peakResidentSpace path ≤
      positiveResidentCap base N := by
  have sampled := (reusedBatch_resident_le (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input
      path.1.1.1).trans_eq (Retry.recovery_resident_allowance base N)
  have select := selected_resident_le base noQuantum N path.1.1.2
  have pack := packed_resident_le base noQuantum N path.1.2
  have reset := finalReset_resident_le base noQuantum N path.2
  refine (Circuit.peakResidentSpace_seq _ _ path).le.trans (SpacePool.max_le ?_ reset)
  refine (Circuit.peakResidentSpace_seq _ _ path.1).le.trans (SpacePool.max_le ?_ pack)
  exact (Circuit.peakResidentSpace_seq _ _ path.1.1).le.trans (SpacePool.max_le sampled select)

include input in
private lemma completedRun_resident_le (count : Nat)
    (path : (completedRun base noQuantum N modulus count).code.Path) :
    (completedRun base noQuantum N modulus count).code.peakResidentSpace path ≤
      Retry.Finite.additionalSpace N count + base.residentSpace := by
  cases count with
  | zero =>
    have peak := Circuit.peakResidentSpace_retain (model := model N) base.canonicalFreshKey
      (.option (.unsignedWord (modulusBits N))) base.canonicalFreshKey_fresh path
    exact peak.le
  | succ count =>
    let step := fun _ : Fin count => nextCompleted base noQuantum N modulus
    have rest := Circuit.forRange_resident_le count step (positiveResidentCap base N)
      (Retry.context_resident_allowance base noQuantum N)
      (fun _ => nextCompleted_resident_le base noQuantum N modulus input) path.2
    exact (Circuit.peakResidentSpace_seq _ _ path).le.trans
      (SpacePool.max_le (firstCompleted_resident_le base noQuantum N modulus input path.1) rest)

include input in
/-- The complete actual run uses the same original resident allowance plus its caller roles. -/
lemma borrowedRun_resident_le (count : Nat)
    (path : (borrowedRun base noQuantum N count).code.Path) :
    (borrowedRun base noQuantum N count).code.peakResidentSpace path ≤
      Retry.Finite.additionalSpace N count + (borrowedContext base N).residentSpace :=
  completedRun_resident_le (borrowedContext base N) (borrowedContext_empty base noQuantum N) N
    (borrowedModulus base N) input count path

private abbrev positiveAuxiliaryCap : SpacePool .quantum :=
  Retry.additionalSpace N + base.auxiliarySpace

private lemma finalReset_auxiliary_le (path : (finalReset base noQuantum N).Path) :
    (finalReset base noQuantum N).peakAuxiliarySpace path ≤ positiveAuxiliaryCap base N := by
  let caller := Retry.callerContext base N
  let callerEmpty := Retry.caller_empty base noQuantum N
  have peak := declaredReuse_reset_peakAuxiliarySpace (Batch.storageContext caller N)
    (Batch.storage_empty caller callerEmpty N) N path
  change (finalReset base noQuantum N).peakAuxiliarySpace path =
    resetSpace N + (Retry.context base noQuantum N).auxiliarySpace at peak
  rw [peak, Retry.declaredRetry_context_auxiliarySpace]
  refine (add_le_add (resetSpace_le_completeScratch N) le_rfl).trans_eq ?_
  unfold positiveAuxiliaryCap Retry.additionalSpace Batch.Recovery.additionalSpace
  ac_rfl

private lemma selected_auxiliary_le (path : (Retry.select base noQuantum N).Path) :
    (Retry.select base noQuantum N).peakAuxiliarySpace path ≤ positiveAuxiliaryCap base N :=
  (Optional.into_auxiliary_le (model := model N)
    (.storage (Retry.factorRef base noQuantum N).toCStorageRef)
    (Retry.selectionRefs base noQuantum N) path).trans
      (Retry.context_auxiliary_allowance base noQuantum N)

private lemma packed_auxiliary_le (path : (Retry.pack base noQuantum N).Path) :
    (Retry.pack base noQuantum N).peakAuxiliarySpace path ≤ positiveAuxiliaryCap base N :=
  (SpacePool.max_zero _).trans_le (Retry.context_auxiliary_allowance base noQuantum N)

include input in
private lemma firstCompleted_auxiliary_le (path : (firstCompleted base noQuantum N modulus).Path) :
    (firstCompleted base noQuantum N modulus).peakAuxiliarySpace path ≤
      positiveAuxiliaryCap base N := by
  have sampled := (initialBatch_auxiliary_le (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input
      path.1.1.2.1).trans_eq (Retry.recovery_auxiliary_allowance base N)
  have allocated := (Retry.slots_peak_auxiliary base N path.1.1.1).trans
    (Retry.caller_auxiliary_allowance base N)
  have select := selected_auxiliary_le base noQuantum N path.1.1.2.2
  have pack := packed_auxiliary_le base noQuantum N path.1.2
  have reset := finalReset_auxiliary_le base noQuantum N path.2
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ reset)
  refine (Circuit.peakAuxiliarySpace_seq _ _ path.1).le.trans (SpacePool.max_le ?_ pack)
  refine (Circuit.peakAuxiliarySpace_seq _ _ path.1.1).le.trans (SpacePool.max_le allocated ?_)
  exact (Circuit.peakAuxiliarySpace_seq _ _ path.1.1.2).le.trans (SpacePool.max_le sampled select)

include input in
private lemma nextCompleted_auxiliary_le (path : (nextCompleted base noQuantum N modulus).Path) :
    (nextCompleted base noQuantum N modulus).peakAuxiliarySpace path ≤
      positiveAuxiliaryCap base N := by
  have sampled := (reusedBatch_auxiliary_le (Retry.callerContext base N)
      (Retry.caller_empty base noQuantum N) N (retryModulus base N modulus) input
      path.1.1.1).trans_eq (Retry.recovery_auxiliary_allowance base N)
  have select := selected_auxiliary_le base noQuantum N path.1.1.2
  have pack := packed_auxiliary_le base noQuantum N path.1.2
  have reset := finalReset_auxiliary_le base noQuantum N path.2
  refine (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans (SpacePool.max_le ?_ reset)
  refine (Circuit.peakAuxiliarySpace_seq _ _ path.1).le.trans (SpacePool.max_le ?_ pack)
  exact (Circuit.peakAuxiliarySpace_seq _ _ path.1.1).le.trans (SpacePool.max_le sampled select)

include input in
private lemma completedRun_auxiliary_le (count : Nat)
    (path : (completedRun base noQuantum N modulus count).code.Path) :
    (completedRun base noQuantum N modulus count).code.peakAuxiliarySpace path ≤
      Retry.Finite.additionalSpace N count + base.auxiliarySpace := by
  cases count with
  | zero =>
    have peak := Circuit.peakAuxiliarySpace_retain (model := model N) base.canonicalFreshKey
      (.option (.unsignedWord (modulusBits N))) base.canonicalFreshKey_fresh path
    exact peak.le
  | succ count =>
    let step := fun _ : Fin count => nextCompleted base noQuantum N modulus
    have rest := Circuit.forRange_auxiliary_le count step (positiveAuxiliaryCap base N)
      (Retry.context_auxiliary_allowance base noQuantum N)
      (fun _ => nextCompleted_auxiliary_le base noQuantum N modulus input) path.2
    exact (Circuit.peakAuxiliarySpace_seq _ _ path).le.trans
      (SpacePool.max_le (firstCompleted_auxiliary_le base noQuantum N modulus input path.1) rest)

include input in
/-- The complete actual run uses the same original auxiliary allowance plus its caller roles. -/
lemma borrowedRun_auxiliary_le (count : Nat)
    (path : (borrowedRun base noQuantum N count).code.Path) :
    (borrowedRun base noQuantum N count).code.peakAuxiliarySpace path ≤
      Retry.Finite.additionalSpace N count + (borrowedContext base N).auxiliarySpace :=
  completedRun_auxiliary_le (borrowedContext base N) (borrowedContext_empty base noQuantum N) N
    (borrowedModulus base N) input count path

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
