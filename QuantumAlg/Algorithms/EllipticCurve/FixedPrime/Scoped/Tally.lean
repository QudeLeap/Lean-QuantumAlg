/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation.ResetMeasurementCount
import all QuantumAlg.Core.Execution.Restart.ResourceCount
import all QuantumAlg.Core.Execution.Restart.Comparison
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources

/-! # One paid-attempt count for measurements and classical work -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped

noncomputable section

open Execution EncodedBit Circuit.PathMetric
open PrimeFieldShortWeierstrass.Arithmetic.Point.Window.Sampling.Recovery

/-- Exact qubit readouts and a work floor on every syntactic path of the same circuit. -/
def Tally {services : ClassicalOracleModel} {a b : RuntimeCtx .quantum} (reads floor : Nat)
    (code : Circuit (StoredWordInput.model services) a b) : Prop :=
  (∀ path : code.Path, resetMeasurements code path = reads) ∧
    ∀ path : code.Path, floor ≤ classicalWork.charge code path

section Serial

variable {services : ClassicalOracleModel} {a b c : RuntimeCtx .quantum}
  (head : Circuit (StoredWordInput.model services) a b)
  (tail : Circuit (StoredWordInput.model services) b c)
  {reads floor : Nat}

/-- A prefix contributes its own measurements. The floor already holds in the suffix. -/
lemma prefix_charge {extra : Nat}
    (count : ∀ path, resetMeasurements head path = extra)
    (work : Tally reads floor tail) :
    Tally (reads + extra) floor (head.seq tail) := by
  constructor
  · intro path
    exact (Circuit.resourcePool_count_seq head tail (resetMeasurementEvent services) path).trans
      ((congrArg₂ Nat.add (count path.1) (work.1 path.2)).trans (Nat.add_comm extra reads))
  · intro path
    exact ((work.2 path.2).trans (Nat.le_add_left _ _)).trans_eq
      (classicalWork.serial head tail path).symm

/-- Classical verification preserves readout counts and can only add work. -/
lemma verify_charge (work : Tally reads floor head)
    (count : ∀ path, resetMeasurements tail path = 0) :
    Tally reads floor (head.seq tail) := by
  constructor
  · intro path
    exact (Circuit.resourcePool_count_seq head tail (resetMeasurementEvent services) path).trans
      ((congrArg₂ Nat.add (work.1 path.1) (count path.2)).trans (Nat.add_zero reads))
  · intro path
    exact ((work.2 path.1).trans (Nat.le_add_right _ _)).trans_eq
      (classicalWork.serial head tail path).symm

end Serial

/-- The same number of paid attempts explains both the exact measurements and the floor. -/
def AttemptCost {services : ClassicalOracleModel} {a b : RuntimeCtx .quantum}
    (later reads floor : Nat) (code : Circuit (StoredWordInput.model services) a b) : Prop :=
  ∀ path : code.Path, ∃ used ≤ later,
    resetMeasurements code path = (used + 1) * reads ∧
      (used + 1) * floor ≤ classicalWork.charge code path

variable {services : ClassicalOracleModel} {initial live final : RuntimeCtx .quantum}
  (accepted : CInputRef live .bit)
  (first : Circuit (StoredWordInput.model services) initial live)
  (paid : Circuit (StoredWordInput.model services) live live)
  (terminal : Circuit (StoredWordInput.model services) live final)

private abbrev pendingCode :=
  Circuit.ifBit accepted (Circuit.id (model := StoredWordInput.model services)
    (allowAllocation := true) live) paid

def retryCode (later : Nat) :=
  (first.seq (Circuit.forRange later fun _ => pendingCode accepted paid)).seq terminal

private lemma pending_charge {reads floor : Nat} (bound : Tally reads floor paid)
    (path : (pendingCode accepted paid).Path) :
    floor * resetMeasurements (pendingCode accepted paid) path ≤
      reads * classicalWork.charge (pendingCode accepted paid) path := by
  change Unit ⊕ paid.Path at path
  cases path with
  | inl skipped => exact Nat.zero_le _
  | inr active =>
    change floor * resetMeasurements paid active ≤ reads * classicalWork.charge paid active
    rw [bound.1, Nat.mul_comm floor]
    exact Nat.mul_le_mul_left _ (bound.2 active)

private lemma compared_cost (used measured work : Nat) {reads floor : Nat}
    (positive : 0 < reads) (count : measured = (used + 1) * reads)
    (compared : floor * measured ≤ reads * work) :
    (used + 1) * floor ≤ work := by
  rw [count, Nat.mul_comm (used + 1), Nat.mul_left_comm, Nat.mul_comm floor] at compared
  exact Nat.le_of_mul_le_mul_left compared positive

private lemma total_reads (start reload used : Nat) :
    start + used * (start + reload) + reload = (used + 1) * (start + reload) := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Assign the final reset to the opening round. Each unskipped later slot pays for its
own reload, while the accepted branch makes no measurements. -/
lemma attempts_charge (later : Nat) {start reload floor : Nat}
    (positive : 0 < start + reload)
    (opening : Tally start floor first) (repeated : Tally (start + reload) floor paid)
    (closing : ∀ path, resetMeasurements terminal path = reload) :
    AttemptCost later (start + reload) floor (retryCode accepted first paid terminal later) := by
  intro path
  obtain ⟨used, le, measured⟩ := Circuit.positive_retry_count_exact
    (model := StoredWordInput.model services) accepted paid first terminal later
    (resetMeasurementEvent services) start (start + reload) reload
    opening.1 repeated.1 closing path
  have same := measured.trans (total_reads start reload used)
  refine ⟨used, le, same, compared_cost used _ _ positive same ?_⟩
  refine compare_retry (eventCount (resetMeasurementEvent services)) classicalWork
    floor (start + reload) first (pendingCode accepted paid) terminal ?_
    (pending_charge accepted paid repeated) later path
  intro left right
  change floor * (resetMeasurements first left + resetMeasurements terminal right) ≤ _
  rw [opening.1, closing, Nat.mul_comm floor]
  exact Nat.mul_le_mul_left _ ((opening.2 left).trans (Nat.le_add_right _ _))

lemma AttemptCost.specialize {a b : RuntimeCtx .quantum} {later reads floor n m : Nat}
    {code : Circuit (StoredWordInput.model services) a b}
    (cost : AttemptCost later reads floor code) (count : reads = n) (work : floor = m) :
    AttemptCost later n m code := by
  subst n m
  exact cost

lemma AttemptCost.count {a b : RuntimeCtx .quantum} {later reads floor : Nat}
    {code : Circuit (StoredWordInput.model services) a b}
    (cost : AttemptCost later reads floor code) (path : code.Path) :
    ∃ used ≤ later, resetMeasurements code path = (used + 1) * reads := by
  obtain ⟨used, within, same, _⟩ := cost path
  exact ⟨used, within, same⟩

lemma count_bound {a b : RuntimeCtx .quantum} {later reads floor limit : Nat}
    {code : Circuit (StoredWordInput.model services) a b}
    (cost : AttemptCost later reads floor code) (fits : (later + 1) * reads ≤ limit)
    (path : code.Path) : resetMeasurements code path ≤ limit := by
  obtain ⟨used, within, same, _⟩ := cost path
  exact same.trans_le ((Nat.mul_le_mul_right reads (Nat.succ_le_succ within)).trans fits)

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Scoped
