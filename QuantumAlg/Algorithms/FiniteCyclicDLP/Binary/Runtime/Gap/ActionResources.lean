/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Gap.Resources
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.NativeAccounting
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.Gap.Record
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Base.UnitaryCircuit.Accounting

/-! # Actual gap-arm records preserve the original quantum charge -/

namespace QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime

open Execution

noncomputable section

private abbrev Model (oracles : OracleModel) (operations : ClassicalOpModel) (width : Nat) :=
  ExecutionModel.quantum (AlgorithmGate.Ratio.model 1 width) oracles operations

variable {ctx : RuntimeCtx .quantum} {width : Nat} {oracles : OracleModel}
    {operations : ClassicalOpModel}
    (active first : CInputRef ctx .bit)
    (full opened : Circuit (Model oracles operations width) ctx ctx false)
    (hadamards : UnitaryCircuit AlgorithmGate.model oracles ctx.quantumLayout)
    (fullRecord : Store ctx → Store ctx × full.Path)
    (openRecord : Store ctx → Store ctx × opened.Path)
    (store : Store ctx)

local notation "chosen" => gapCode active first full opened hadamards
local notation "recorded" => gapCodeRecord active first full opened hadamards fullRecord openRecord
local notation "hCode" => Circuit.unitary (ctx := ctx) (allowAllocation := false)
  (operations := operations) (classicalOracles := ClassicalOracleModel.empty)
  (AlgorithmGate.Ratio.includeWord (numeratorWidth := 1) (denominatorWidth := width) hadamards)

/-- The inactive real path contains no stored quantum arm. -/
lemma gapCodeRecord_idle_path (off : (store.read active).toBool = false) :
    (recorded store).2 = Sum.inr () := by
  simp [gapCodeRecord, Circuit.ifBitStoreRecord, off]
  rfl

/-- The first active real path uses the actual full-rotation record. -/
lemma gapCodeRecord_first_path (on : (store.read active).toBool = true)
    (firstOn : (store.read first).toBool = true) :
    (recorded store).2 = Sum.inl (Sum.inl (fullRecord store).2, ()) := by
  simp [gapCodeRecord, Circuit.ifBitStoreRecord, Circuit.sequenceStoreRecord, on, firstOn]
  rfl

/-- Every later active real path uses the placed original open-controlled rotation record. -/
lemma gapCodeRecord_later_path (on : (store.read active).toBool = true)
    (firstOff : (store.read first).toBool = false) :
    (recorded store).2 = Sum.inl (Sum.inr (openRecord store).2, ()) := by
  simp [gapCodeRecord, Circuit.ifBitStoreRecord, Circuit.sequenceStoreRecord, on, firstOff]
  rfl

/-- The stored Hadamard sequence has the same gate/query count in the ratio model. -/
lemma includedHadamards_count
    (event : Resource.Event (.quantum AlgorithmGate.model oracles operations)) :
    ResourcePool.count (AlgorithmGate.Ratio.includeEvent (numeratorWidth := 1)
      (denominatorWidth := width) event) ((hCode).resourcePool ()) =
      ResourcePool.count event (hadamards.eventCost operations) := by
  change ResourcePool.count _ (ResourcePool.ofList
    ((AlgorithmGate.Ratio.includeWord (numeratorWidth := 1) (denominatorWidth := width)
      hadamards).eventTrace operations ClassicalOracleModel.empty)) = _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost
    (AlgorithmGate.Ratio.includeWord (numeratorWidth := 1) (denominatorWidth := width) hadamards)
    operations ClassicalOracleModel.empty]
  exact AlgorithmGate.Ratio.includeWord_event_count hadamards event

/-- The original unit-duration depth dominates the actual Hadamard contribution. -/
lemma includedHadamards_quantumTime :
    (hCode).quantumTime () ≤ hadamards.evaluatedEventDepth (fun _ => 1) := by
  apply ((hCode).quantumTime_le_unitDepth ()).trans
  change DepthExpr.depthEval (fun _ => 1)
    ((AlgorithmGate.Ratio.includeWord (numeratorWidth := 1) (denominatorWidth := width)
      hadamards).eventDepth operations ClassicalOracleModel.empty) ≤ _
  rw [AlgorithmGate.Ratio.includeWord_eventDepth, DepthExpr.depthEval_mapSchedule]
  exact Nat.le_of_eq (UnitaryCircuit.unitaryCircuit_unit_depth_classical_context hadamards
    operations ClassicalOracleModel.empty)

/-- The concrete rotation and its native H word contribute additive counts. -/
lemma gapCode_first_count (event : Resource.Event (Model oracles operations width))
    (path : full.Path) :
    ResourcePool.count event ((chosen).resourcePool (Sum.inl (Sum.inl path, ()))) =
      ResourcePool.count event (full.resourcePool path) +
        ResourcePool.count event ((hCode).resourcePool ()) :=
  Circuit.resourcePool_count_seq
    (Circuit.ifBit (model := Model oracles operations width) first full opened) hCode event
    ((Sum.inl path : full.Path ⊕ opened.Path), ())

lemma gapCode_later_count (event : Resource.Event (Model oracles operations width))
    (path : opened.Path) :
    ResourcePool.count event ((chosen).resourcePool (Sum.inl (Sum.inr path, ()))) =
      ResourcePool.count event (opened.resourcePool path) +
        ResourcePool.count event ((hCode).resourcePool ()) :=
  Circuit.resourcePool_count_seq
    (Circuit.ifBit (model := Model oracles operations width) first full opened) hCode event
    ((Sum.inr path : full.Path ⊕ opened.Path), ())

lemma gapCode_first_quantumTime (path : full.Path) :
    (chosen).quantumTime (Sum.inl (Sum.inl path, ())) =
      full.quantumTime path + (hCode).quantumTime () :=
  Circuit.quantumTime_seq
    (Circuit.ifBit (model := Model oracles operations width) first full opened) hCode
    (Sum.inl path : full.Path ⊕ opened.Path) ()

lemma gapCode_later_quantumTime (path : opened.Path) :
    (chosen).quantumTime (Sum.inl (Sum.inr path, ())) =
      opened.quantumTime path + (hCode).quantumTime () :=
  Circuit.quantumTime_seq
    (Circuit.ifBit (model := Model oracles operations width) first full opened) hCode
    (Sum.inr path : full.Path ⊕ opened.Path) ()

end

end QuantumAlg.FiniteCyclicDLP.OrderPreparation.Runtime
