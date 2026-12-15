/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Reuse.Reset
import all QuantumAlg.Core.Execution.Circuit.Weighted
import all QuantumAlg.Primitives.ZReset.Bank.Parallel.Bounds

/-! # Exact original reset resources, native duration and scratch space -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared

open Execution

noncomputable section

/-- The actual parent reset owns one classical measurement cell per original bank wire. -/
def resetSpace (N : Nat) : SpacePool .quantum :=
  ShortDLP.totalQubits (Native.parameters N) • SpacePool.ofShape (.finite 2)

/-- A nonempty bank has one selected correction layer; the empty bank has no work. -/
public def resetQuantumTime (N : Nat) : Nat :=
  if ShortDLP.totalQubits (Native.parameters N) = 0 then 0 else 1

variable {N : Nat}

/-- Each original bank wire reserves one Z and at most one native X correction. -/
def resetEventBudget (N : Nat) : ResourcePool (model N) :=
  ZReset.Bank.envelope (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (ShortDLP.totalQubits (Native.parameters N)) BitWord.model

/-- A total-work allowance reserves both actual native durations per bank wire. -/
def resetDurationBudget (N : Nat)
    (duration : Resource.Event (model N) → Nat) : Nat :=
  ShortDLP.totalQubits (Native.parameters N) *
    (duration (.measurement (2 : ℕ+)) + duration (.gate .singleQubit))

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = [])
  (N : Nat)

private lemma context_width :
    (Native.context base noQuantum N).systemCount =
      ShortDLP.totalQubits (Native.parameters N) := by
  have count := congrArg List.length (Native.nativeOracle_context_wires base noQuantum N)
  simpa only [RuntimeCtx.systemCount, QuantumLayout.wires_length] using count

/-- The actual scoped reset obeys the independent width allowance in the same declared model. -/
lemma declaredReuse_reset_resourcePool_le (path : (resetBank base noQuantum N).Path) :
    (resetBank base noQuantum N).resourcePool path ≤ resetEventBudget N := by
  have bounded := ZReset.BankParallel.code_eventEnvelope_le (services := .empty)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (operations := BitWord.model)
    (Native.nativeOracle_context_qubits N (Native.nativeOracle_context_wires base noQuantum N))
    path
  exact bounded.trans_eq (congrArg
    (fun width => ZReset.Bank.envelope
      (oracles := ShortDLP.declaredModel N (Native.parameters N)) width BitWord.model)
    (context_width base noQuantum N))

/-- Zero corrections may be empty; every actual reset path has at most two events per qubit. -/
lemma declaredReuse_reset_eventTrace_length_le
    (path : (resetBank base noQuantum N).Path) :
    ((resetBank base noQuantum N).eventTrace path).length ≤
      2 * ShortDLP.totalQubits (Native.parameters N) := by
  exact (ZReset.BankParallel.code_eventTrace_length_le (services := .empty)
    (oracles := ShortDLP.declaredModel N (Native.parameters N))
    (operations := BitWord.model)
    (Native.nativeOracle_context_qubits N (Native.nativeOracle_context_wires base noQuantum N))
    path).trans_eq (congrArg (2 * ·) (context_width base noQuantum N))

/-- Arbitrary native durations are bounded by the total work of the actual reset prefix. -/
lemma declaredReuse_reset_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (resetBank base noQuantum N).Path) :
    (resetBank base noQuantum N).depth duration path ≤
      resetDurationBudget N duration := by
  refine (Circuit.depth_le_weightedCount_of_pool_le (resetBank base noQuantum N)
    duration (resetEventBudget N) path
    (declaredReuse_reset_resourcePool_le base noQuantum N path)).trans_eq ?_
  simp only [resetEventBudget, resetDurationBudget, ZReset.Bank.envelope, ZReset.eventEnvelope,
    ResourcePool.weightedCount_nsmul, ResourcePool.weightedCount_add,
    ResourcePool.weightedCount_singleton, Nat.one_mul]

/-- Actual reset time follows the single correction layer, including the empty case. -/
lemma declaredReuse_reset_quantumTime_le (path : (resetBank base noQuantum N).Path) :
    (resetBank base noQuantum N).quantumTime path ≤ resetQuantumTime N := by
  have bounded := ZReset.BankParallel.code_quantumTime_le_layer (services := .empty)
    (oracles := ShortDLP.declaredModel N (Native.parameters N)) (operations := BitWord.model)
    (Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)) path
  rw [context_width base noQuantum N] at bounded
  exact bounded

/-- Every reset result cell is present together at the actual resident peak. -/
lemma declaredReuse_reset_peakResidentSpace
    (path : (resetBank base noQuantum N).Path) :
    (resetBank base noQuantum N).peakResidentSpace path =
      resetSpace N + (Native.context base noQuantum N).residentSpace := by
  have peak := ZReset.BankParallel.code_peakResidentSpace (services := .empty)
    (oracles := ShortDLP.declaredModel N (Native.parameters N)) (operations := BitWord.model)
    (Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)) path
  rw [context_width base noQuantum N] at peak
  exact peak

/-- Every reset result cell is charged at the actual auxiliary peak. -/
lemma declaredReuse_reset_peakAuxiliarySpace
    (path : (resetBank base noQuantum N).Path) :
    (resetBank base noQuantum N).peakAuxiliarySpace path =
      resetSpace N + (Native.context base noQuantum N).auxiliarySpace := by
  have peak := ZReset.BankParallel.code_peakAuxiliarySpace (services := .empty)
    (oracles := ShortDLP.declaredModel N (Native.parameters N)) (operations := BitWord.model)
    (Native.nativeOracle_context_qubits N
      (Native.nativeOracle_context_wires base noQuantum N)) path
  rw [context_width base noQuantum N] at peak
  exact peak


end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared
