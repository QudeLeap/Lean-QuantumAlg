/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Charges
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Frames
import all QuantumAlg.Algorithms.EllipticCurve.FixedPrime.Classical.Decision
import all QuantumAlg.Core.Algorithm.AlgorithmRun.PositivePath
import all QuantumAlg.Core.Execution.Circuit.Support.Path
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Metrics.Resources
import all QuantumAlg.Core.Base.Depth.WeightedCost
import all QuantumAlg.Core.Execution.Trace.Resident
import all QuantumAlg.Core.Execution.Trace.Resident.Control
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Supported
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Preparation.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Prefix.Resources
import all QuantumAlg.Components.Classical.EllipticCurve.SmallOrder.Output.Transfer.Resources
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Program
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Space
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Events
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Hybrid.Flag
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Empty
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Ports

/-! # Syntactic and supported costs for the two branches of a positive retry count -/

namespace QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical

noncomputable section

open Execution EncodedBit ClassicalRoutines.EllipticCurve
open PrimeFieldShortWeierstrass.Arithmetic
open Point.Window
open Query.Sparse.Source Sampling.Recovery Circuit.PathMetric

local instance {α : Type} : DecidableEq α := _root_.Classical.decEq α

attribute [local irreducible] Circuit.peakResidentSpace RuntimeCtx.residentSpace
  Circuit.execute Circuit.pathFintype

def scanBits (w s : Nat) :=
  SmallOrder.Output.transferSpace .quantum (s + 4) .classicalBits +
    (resultBits s + liveBits w s)

def fullDecision (w s : Nat) :=
  (SmallOrder.Preparation.envelope (StoredWordInput.model .empty) w s
    (SmallOrder.Preparation.windowBaseCount s)).card

def smallDecision (w s : Nat) :=
  (SmallOrder.Prefix.envelope (StoredWordInput.model .empty) w s).card

def largeDecision (w s : Nat) :=
  (SmallOrder.Preparation.largeEnvelope (StoredWordInput.model .empty) w s
    (SmallOrder.Preparation.windowBaseCount s)).card

def selectedDecision (w s order : Nat) :=
  if order ≤ SmallOrder.cutoff s then smallDecision w s else largeDecision w s

def supportedWork (w s order measured : Nat) :=
  selectedDecision w s order + if decide (order ≤ SmallOrder.cutoff s) then 2 else measured

variable (base : RuntimeCtx .quantum) (w s : Nat) (empty : base.quantumWires = [])
  (params : Sparse.Parameters) (within : Sparse.width params ≤ w)
  (odd : Sparse.modulus params % 2 = 1) (nontrivial : 1 < Sparse.modulus params)
  (reflection : WindowReflection w) (input : CInputRef base (Input.shape w s))

private abbrev initial := testedOrder base w s .empty input

private abbrev scanned := scanTail base w s empty .empty

private abbrev measured (later : Nat) :=
  measuredTail base w s empty params within odd nontrivial .empty reflection input later

private abbrev attempt (later : Nat) :=
  hybridPositiveRun base w s empty params within odd nontrivial .empty reflection input later

private lemma scan_peak :
    (scanned base w s empty).ClassicalBound (scanBits w s + base.residentSpace .classicalBits) := by
  intro path
  have bound := (scan_tail_space base w s empty .empty path).1 .classicalBits
  have result := output_bits s (RetryContext base w s empty)
  rw [live_bits] at result
  refine bound.trans ?_
  change SmallOrder.Output.transferSpace .quantum (s + 4) .classicalBits +
    (retryOutputContext (RetryContext base w s empty) s).residentSpace .classicalBits ≤ _
  rw [result]
  simp only [scanBits, Nat.add_assoc, le_refl]

private lemma scan_work : WorkWithin (scanned base w s empty) 2 := by
  intro path
  have bound := scan_tail_pool base w s empty .empty path
  refine (ResourcePool.weightedCount_mono Resource.Event.classicalOperationWeight bound).trans ?_
  simp [scanTailBudget, ResourcePool.scale, SmallOrder.Output.transferEnvelope,
    SmallOrder.Output.unpackEvent, SmallOrder.Output.packEvent,
    Resource.Event.classicalOperationWeight]

variable {limit later : Nat}

lemma positive_peak
    (large : (measured base w s empty params within odd nontrivial reflection input
      later).ClassicalBound (limit + base.residentSpace .classicalBits)) :
    (attempt base w s empty params within odd nontrivial reflection input later).code.ClassicalBound
      (max (preparationBits w s) (max (scanBits w s) limit) +
        base.residentSpace .classicalBits) := by
  have start : (initial base w s input).ClassicalBound
      (preparationBits w s + base.residentSpace .classicalBits) := fun path =>
    SmallOrder.Preparation.code_resident_le (model := StoredWordInput.model .empty)
      (SmallOrder.Preparation.windowBaseCount s) input path .classicalBits
  have small := scan_peak base w s empty
  exact (start.mono (Nat.add_le_add (le_max_left _ _) le_rfl)).seq
    (Circuit.ClassicalBound.branches (scanFlag base w s)
      (small.mono (Nat.add_le_add ((le_max_left _ _).trans (le_max_right _ _)) le_rfl))
      (large.mono (Nat.add_le_add ((le_max_right _ _).trans (le_max_right _ _)) le_rfl)))

variable (large : WorkWithin
  (measured base w s empty params within odd nontrivial reflection input later) limit)

include large in
lemma positive_work :
    WorkWithin (attempt base w s empty params within odd nontrivial reflection input later).code
      (fullDecision w s + max 2 limit) :=
  work_seq _ _ (decision_work (model := StoredWordInput.model .empty)
    (SmallOrder.Preparation.windowBaseCount s) input (fullDecision w s) le_rfl)
    (either_work (scanFlag base w s) _ _ (scan_work base w s empty) large)

private lemma positive_suffix {model : ExecutionModel} {a b c : RuntimeCtx model.kind}
    (left : Circuit model a b) (right : Circuit model b c) {R : Register}
    {H : Type} [Fintype H] {state : State a R (model.HiddenState × H)}
    {env : model.Environment} {path : (left.seq right).Path}
    (active : (left.seq right).PositivePath env state path) :
    right.PositivePath env (left.execute env R state) path.2 := by
  obtain ⟨value, live, rfl⟩ := active
  exact (Circuit.seq_path_support env left right state value live).2

attribute [local irreducible] classicalWork Circuit.resourcePool
  SmallOrder.Preparation.largeEnvelope SmallOrder.Prefix.envelope

private lemma tested_cost
    (env : (StoredWordInput.model .empty).Environment) (R : Register)
    (witness : Input.Witness w s)
    {H : Type} [Fintype H] (tagged : State base R (ClassicalOracleModel.empty.HiddenState × H))
    (legal : ∀ entry, 0 < (tagged.block entry).mass → Input.valid witness (entry.1.read input))
    {path : (initial base w s input).Path}
    (trace : (initial base w s input).PositivePath env tagged path) :
    classicalWork.charge (initial base w s input) path ≤
      selectedDecision w s witness.instanceData.subgroupOrder := by
  unfold selectedDecision
  split
  · rename_i small
    exact small_decision_work (model := StoredWordInput.model .empty)
      (env := env) (R := R) (H := H) (rows := SmallOrder.Preparation.windowBaseCount s)
      (path := path) input witness tagged legal small trace
  · rename_i large
    exact large_decision_work (model := StoredWordInput.model .empty)
      (env := env) (R := R) (H := H) (count := SmallOrder.Preparation.windowBaseCount s)
      (path := path) (limit := largeDecision w s) input witness tagged legal
      (Nat.lt_of_not_ge large) le_rfl trace

private lemma tested_flag
    (env : (StoredWordInput.model .empty).Environment) (R : Register)
    (witness : Input.Witness w s)
    {H : Type} [Fintype H] (tagged : State base R (ClassicalOracleModel.empty.HiddenState × H))
    (legal : ∀ entry, 0 < (tagged.block entry).mass → Input.valid witness (entry.1.read input))
    (entry) (live : 0 < (((initial base w s input).execute env R tagged).block entry).mass) :
    (entry.1.read (scanFlag base w s)).toBool =
      decide (witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s) := by
  by_cases small : witness.instanceData.subgroupOrder ≤ SmallOrder.cutoff s
  · exact (small_order_records base w s (services := .empty) env input witness
      (R := R) (History := H) tagged legal small entry live).1.trans
        (decide_eq_true small).symm
  · exact (large_order_flag base w s (services := .empty) env input witness
      (R := R) (History := H) tagged legal small entry live).trans
        (decide_eq_false small).symm

private lemma selected_cost {post : RuntimeCtx .quantum}
    (short long : Circuit (StoredWordInput.model .empty) (scanContext base w s) post)
    (quick : WorkWithin short 2) (slow : WorkWithin long limit)
    (env : (StoredWordInput.model .empty).Environment) (R : Register)
    (witness : Input.Witness w s)
    {H : Type} [Fintype H] (tagged : State base R (ClassicalOracleModel.empty.HiddenState × H))
    (legal : ∀ entry, 0 < (tagged.block entry).mass → Input.valid witness (entry.1.read input))
    {path : ((initial base w s input).seq (.ifBit (scanFlag base w s) short long)).Path}
    (trace : ((initial base w s input).seq (.ifBit (scanFlag base w s) short long)).PositivePath
      env tagged path) :
    classicalWork.charge ((initial base w s input).seq (.ifBit (scanFlag base w s) short long))
      path ≤ supportedWork w s witness.instanceData.subgroupOrder limit := by
  let decision := initial base w s input
  let flag := scanFlag base w s
  have start := trace.first decision (.ifBit flag short long)
  have rest := positive_suffix decision (.ifBit flag short long) (env := env) (R := R)
    (state := tagged) (path := path) trace
  refine (classicalWork.serial decision (.ifBit flag short long) path).trans_le ?_
  have first := tested_cost base w s input env R witness tagged legal (path := path.1) start
  have fixed := tested_flag base w s input env R witness tagged legal
  have second := supported_branch_work flag short long quick slow env R
    (decision.execute env R tagged) _ fixed (path := path.2) rest
  exact Nat.add_le_add first second

include large in
lemma positive_supported (env : (StoredWordInput.model .empty).Environment) (R : Register)
    (witness : Input.Witness w s)
    (state : ExecutionState (Store base × ClassicalOracleModel.empty.HiddenState)
      (Register.prod base.register R))
    (valid : ∀ entry, 0 < (state.block entry).mass → Input.valid witness (entry.1.read input))
    {path : (attempt base w s empty params within odd nontrivial reflection input later).code.Path}
    (supported : (attempt base w s empty params within odd nontrivial reflection input
      later).Supports env R state path) :
    classicalWork.charge
      (attempt base w s empty params within odd nontrivial reflection input later).code path ≤
        supportedWork w s witness.instanceData.subgroupOrder limit := by
  exact selected_cost base w s input (scanned base w s empty)
    (measured base w s empty params within odd nontrivial reflection input later)
    (scan_work base w s empty) large env R witness (H := Store base) _
    (tagged_valid (A := Store base) (B := ClassicalOracleModel.empty.HiddenState)
      (R := Register.prod base.register R) state (fun store => Input.valid witness
        (store.read input)) valid)
    (path := path) supported.positivePath

end

end QuantumAlg.EllipticCurve.LogicalResources.FixedPrime.Classical
