/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.Classical.Endpoint
public import QuantumAlg.Components.Classical.Model.BitWord.Execution
import all QuantumAlg.Core.Algorithm.Borrowed
import all QuantumAlg.Core.Execution.Borrowed.Support
import all QuantumAlg.Core.Execution.Circuit.Restoration
import all QuantumAlg.Core.Execution.Circuit.Weighted
public import QuantumAlg.Util.Classical.Modular.Basic
public import QuantumAlg.Util.Classical.OrderRecovery
public import QuantumAlg.Components.Classical.OrderRecovery.Native.Encoding
public import QuantumAlg.Components.Classical.OrderRecovery.Native.Budget
public import QuantumAlg.Core.Base.Accounting.ClassicalWeight
public import QuantumAlg.Core.Base.Accounting.Weighted
import all QuantumAlg.Algorithms.Classical.Endpoint
import all QuantumAlg.Util.Classical.OrderRecovery
import all QuantumAlg.Core.Algorithm.RelationalLaws
import all QuantumAlg.Core.Algorithm.ClassicalOp
import all QuantumAlg.Core.Algorithm.Problem
import all QuantumAlg.Core.Algorithm.Solves
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Encoding
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Components.Classical.OrderRecovery.Native.Retained
import all QuantumAlg.Components.Classical.OrderRecovery.Native.ClassicalCounts

/-!
# Native recovery of the first accepted continued-fraction denominator

The stored canonical unit base and arbitrary phase bits enter the actual finite
continued-fraction scan. Its first accepted denominator is retained as an
optional word. The source explains continued-fraction recovery in
[Sho95, source.tex:1624-1635]; the deterministic finite scan and native budgets
below are implementation refinements, without a least-order claim for every sample.
-/

namespace QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

open ClassicalRoutines.OrderRecovery.Native

/-- Read the original borrowed base and raw phase bits as one structural pair. -/
public def inputRef (modulusWidth phaseBits : Nat) :
    CInputRef (Standard.pre (inputShape modulusWidth phaseBits))
      (inputShape modulusWidth phaseBits) :=
  .storage (CStorageRef.borrowedInputHead RuntimeCtx.empty ⟨0⟩
    (inputShape modulusWidth phaseBits) (by decide))

/-- Every supported local store contains a canonical unit; the phase bits are unrestricted. -/
@[expose] public def valid {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (state : ExecutionState
      (Execution.Store (Standard.pre (inputShape modulusWidth phaseBits)))
      (Standard.pre (inputShape modulusWidth phaseBits)).register) : Prop :=
  ∀ store, 0 < (state.block store).mass →
    match (store.read (inputRef modulusWidth phaseBits)).first with
    | .canonicalResidue base => base.val < spec.modulus ∧ Nat.Coprime base.val spec.modulus

/-- The actual option equals the original source result, including none and first acceptance. -/
@[expose] public def accepts {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (store : Execution.Store (Standard.pre (inputShape modulusWidth phaseBits)))
    (output : CShape.Value (outputShape phaseBits)) : Prop :=
  ∃ source : ClassicalAlgorithms.OrderRecovery.Input
      (⟨spec⟩ : ClassicalAlgorithms.OrderRecovery.Spec modulusWidth phaseBits),
    store.read (inputRef modulusWidth phaseBits) =
      .product (.canonicalResidue source.base) (.bits source.terminalBits) ∧
    output = match ClassicalAlgorithms.OrderRecovery.recoverUnitOrder ⟨spec⟩ source with
      | none => .optionNone
      | some word => .optionSome (.unsignedWord word)

/-- Retain one option cell, execute actual native recovery, and seal the complete output. -/
public def algorithm {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    Algorithm (.classical BitWord.model .empty) (Standard.pre (inputShape modulusWidth phaseBits))
      (Standard.post (inputShape modulusWidth phaseBits) (outputShape phaseBits))
      (outputShape phaseBits) where
  run := Standard.run (retainedCircuit (model := .classical BitWord.model .empty) ⟨spec⟩ (inputRef
    modulusWidth phaseBits)
    Standard.resultKey (Standard.resultFresh (inputShape modulusWidth phaseBits)))

/-- The complete output contains every final live input and result key. -/
public lemma orderRecoveryEndpoint_output_listing {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :
    (algorithm (phaseBits := phaseBits) spec).run.output.listing =
      (Standard.post (inputShape modulusWidth phaseBits) (outputShape phaseBits)).keys := by
  exact Output.all_listing _ _

/-- The real native recovery obeys the closed classical-operation allowance on every path. -/
public lemma orderRecoveryEndpoint_classical_operations_le {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (path : (algorithm (phaseBits := phaseBits) spec).run.code.Path) :
    ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm (phaseBits := phaseBits) spec).run.code.resourcePool path) ≤
      4 * (phaseBits + 1) + 4 +
        2 * (phaseBits + 1) * (2 * modulusWidth + 18 + 6 * (phaseBits + 1)) := by
  have bounded := nativeRecovery_retained_pool_le (model := .classical BitWord.model .empty)
    ⟨spec⟩ (inputRef modulusWidth phaseBits)
    Standard.resultKey (Standard.resultFresh (inputShape modulusWidth phaseBits)) path
  have counted : ResourcePool.weightedCount Resource.Event.classicalOperationWeight
      ((algorithm (phaseBits := phaseBits) spec).run.code.resourcePool path) ≤
      ResourcePool.weightedCount Resource.Event.classicalOperationWeight
        (eventEnvelope (.classical BitWord.model .empty) modulusWidth phaseBits) := by
    obtain ⟨rest, same⟩ := Multiset.le_iff_exists_add.mp bounded
    rw [same, ResourcePool.weightedCount_add]
    exact Nat.le_add_right _ _
  exact counted.trans_eq (eventEnvelope_classicalCount (.classical BitWord.model .empty)
    modulusWidth phaseBits)

private def code {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth) :=
  (algorithm (phaseBits := phaseBits) spec).run.code

private noncomputable def finalStore {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (store : Execution.Store (Standard.pre (inputShape modulusWidth phaseBits))) :
    Execution.Store
      (Standard.post (inputShape modulusWidth phaseBits) (outputShape phaseBits)) :=
  (retainedStep (model := .classical BitWord.model .empty) ⟨spec⟩ (inputRef modulusWidth
    phaseBits) Standard.resultKey
    (Standard.resultFresh (inputShape modulusWidth phaseBits)) store).1

private lemma finalStore_accepts {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (store : Execution.Store (Standard.pre (inputShape modulusWidth phaseBits)))
    (sourceGood : match (store.read (inputRef modulusWidth phaseBits)).first with
      | .canonicalResidue base => base.val < spec.modulus ∧ Nat.Coprime base.val spec.modulus) :
    accepts (phaseBits := phaseBits) spec store
      ((finalStore (phaseBits := phaseBits) spec store).read
      (Standard.resultRef (inputShape modulusWidth phaseBits) (outputShape phaseBits))) := by
  cases stored : store.read (inputRef modulusWidth phaseBits) with
  | product base bits =>
    cases base with
    | canonicalResidue base =>
      cases bits with
      | bits bits =>
        have good : base.val < spec.modulus ∧ Nat.Coprime base.val spec.modulus := by
          simpa only [stored, CShape.Value.first] using sourceGood
        let source : ClassicalAlgorithms.OrderRecovery.Input
            (⟨spec⟩ : ClassicalAlgorithms.OrderRecovery.Spec modulusWidth phaseBits) :=
          ⟨base, good.1, good.2, bits⟩
        refine ⟨source, stored, ?_⟩
        have result := nativeRecovery_retained_result (model := .classical BitWord.model .empty)
          ⟨spec⟩ source
          (inputRef modulusWidth phaseBits) Standard.resultKey
          (Standard.resultFresh (inputShape modulusWidth phaseBits)) store stored
        change (finalStore (phaseBits := phaseBits) spec store).read
          (Standard.resultRef (inputShape modulusWidth phaseBits) (outputShape phaseBits)) =
            encodeOutput (ClassicalAlgorithms.OrderRecovery.recoverUnitOrder ⟨spec⟩ source)
            at result
        rw [result]
        cases ClassicalAlgorithms.OrderRecovery.recoverUnitOrder ⟨spec⟩ source <;> rfl

private def finalRecord {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (entry : Execution.Store (Standard.pre (inputShape modulusWidth phaseBits)) ×
      ClassicalOracleModel.empty.HiddenState) :
    (algorithm (phaseBits := phaseBits) spec).run.Record :=
  let result := retainedStep (model := .classical BitWord.model .empty)
    ⟨spec⟩ (inputRef modulusWidth phaseBits) Standard.resultKey
    (Standard.resultFresh (inputShape modulusWidth phaseBits)) entry.1
  (result.1, (entry.2, (entry.1, result.2)))

private lemma execution_eq_map {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    (Reference : Register)
    (state : ExecutionState
      (Execution.Store (Standard.pre (inputShape modulusWidth phaseBits)) ×
        ClassicalOracleModel.empty.HiddenState)
      (Register.prod (Standard.pre (inputShape modulusWidth phaseBits)).register Reference)) :
    (algorithm (phaseBits := phaseBits) spec).run.execute environment Reference state =
      state.mapClassical (finalRecord (phaseBits := phaseBits) spec) := by
  change (retainedCircuit (model := .classical BitWord.model .empty)
    ⟨spec⟩ (inputRef modulusWidth phaseBits) Standard.resultKey
    (Standard.resultFresh (inputShape modulusWidth phaseBits))).execute environment Reference
      (state.mapClassical (fun entry => (entry.1, (entry.2, entry.1)))) = _
  rw [nativeRecovery_retained_execute]
  simp only [ExecutionState.executionState_mapClassical_comp, Function.comp_def]
  exact ExecutionState.executionState_mapClassical_congr _ rfl

private lemma relational_distribution {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (Standard.pre (inputShape modulusWidth phaseBits))
      Reference) :
    (algorithm (phaseBits := phaseBits) spec).relationalDistribution environment input =
      (input.state.toPMF input.normalized).map (fun store => (store.1,
        (finalStore (phaseBits := phaseBits) spec store.1).read
          (Standard.resultRef (inputShape modulusWidth phaseBits) (outputShape phaseBits)))) := by
  have actual := AlgorithmRun.relationalDistribution_eq_map_of_block_mass
    (algorithm (phaseBits := phaseBits) spec).run environment input
    (finalRecord (phaseBits := phaseBits) spec) (by
      intro record
      rw [execution_eq_map]
      rfl)
  change (algorithm (phaseBits := phaseBits) spec).run.relationalDistribution environment input = _
  rw [actual]
  congr 1

private lemma success_probability {modulusWidth phaseBits : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec modulusWidth)
    (environment : (ExecutionModel.classical BitWord.model .empty).Environment)
    {Reference : Register}
    (input : Execution.OracleInput .empty (Standard.pre (inputShape modulusWidth phaseBits))
      Reference)
    (inputValid : valid (phaseBits := phaseBits) spec input.caller.localState) :
    (1 : ENNReal) ≤
      ((algorithm (phaseBits := phaseBits) spec).relationalDistribution
      environment input).toOuterMeasure
      {pair | accepts (phaseBits := phaseBits) spec pair.1 pair.2} := by
  rw [relational_distribution]
  apply le_of_eq
  symm
  apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
  intro pair supported
  obtain ⟨store, inputSupported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp supported
  have localSupported := input.caller_local_mass_pos_of_joint store
    ((ExecutionState.mem_support_toPMF_iff input.state input.normalized store).mp inputSupported)
  exact finalStore_accepts (phaseBits := phaseBits) spec store.1
    (inputValid store.1 localSupported)

end

end QuantumAlg.ClassicalEndpoints.Recovery.OrderRecovery
