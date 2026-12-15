/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Runtime.Bank.Initialization
import all QuantumAlg.Core.Execution.Preparation.Source
import all QuantumAlg.Core.Execution.Interpret.Laws

/-!
# Actual caller inputs after the two runtime-bank preparations

Both real preparation paths and the entire service/history label are kept.
Every supported output originates in one supported caller block; structural
reads therefore retain that block's actual inputs without a new value premise.
-/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank

namespace Initialization

open Execution

noncomputable section

local instance {α : Type} : DecidableEq α := Classical.decEq α

/-- A positive output block retains its whole original label and the stated actual path. -/
private def HasSourceRecord {model : ExecutionModel} {before after : RuntimeCtx model.kind}
    (code : Circuit model before after) (environment : model.Environment)
    (push : Store before → Store after) (path : code.Path) : Prop :=
  ∀ (Reference : Register) {History : Type} [Fintype History]
    (state : State before Reference (model.HiddenState × History))
    (result : Store after × (model.HiddenState × (History × code.Path))),
    0 < ((code.execute environment Reference state).block result).mass →
      ∃ original, 0 < (state.block original).mass ∧
        (push original.1, (original.2.1, (original.2.2, path))) = result

/-- A positive history pushforward has a positive input block with its exact label. -/
private lemma mapHistory_supported_source {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {H K : Type} [Fintype H] [Fintype K]
    (state : State ctx Reference H) (historyMap : H → K)
    (result : Store ctx × K)
    (positive : 0 < ((state.mapHistory historyMap).block result).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      (original.1, historyMap original.2) = result := by
  obtain ⟨original, same, supported⟩ :=
    (ExecutionState.mapClassical_block_mass_pos_iff state
      (fun entry => (entry.1, historyMap entry.2)) result).mp positive
  exact ⟨original, supported, same⟩

/-- Reassociation composes exact source labels without reducing either state transformer. -/
private lemma sourceLabels_seq {A B C Hidden History First Second : Type}
    (firstPush : A → B) (secondPush : B → C) (firstPath : First) (secondPath : Second)
    (original : A × (Hidden × History))
    (middle : B × (Hidden × (History × First)))
    (nested : C × (Hidden × ((History × First) × Second)))
    (result : C × (Hidden × (History × (First × Second))))
    (firstSame : (firstPush original.1, (original.2.1, (original.2.2, firstPath))) = middle)
    (secondSame : (secondPush middle.1, (middle.2.1, (middle.2.2, secondPath))) = nested)
    (finalSame : (nested.1,
      (nested.2.1, (nested.2.2.1.1, (nested.2.2.1.2, nested.2.2.2)))) = result) :
    (secondPush (firstPush original.1),
      (original.2.1, (original.2.2, (firstPath, secondPath)))) = result := by
  subst middle
  subst nested
  exact finalSame

/-- Source records compose with the interpreter's actual history reassociation. -/
private lemma sourceRecord_seq {model : ExecutionModel}
    {before middle after : RuntimeCtx model.kind}
    (first : Circuit model before middle) (second : Circuit model middle after)
    (environment : model.Environment)
    (firstPush : Store before → Store middle) (secondPush : Store middle → Store after)
    (firstPath : first.Path) (secondPath : second.Path)
    (firstSource : HasSourceRecord first environment firstPush firstPath)
    (secondSource : HasSourceRecord second environment secondPush secondPath) :
    HasSourceRecord (first.seq second) environment
      (fun store => secondPush (firstPush store)) (firstPath, secondPath) := by
  intro reference history historyFinite state result positive
  rw [Circuit.execute_seq] at positive
  obtain ⟨nested, nestedPositive, finalSame⟩ := mapHistory_supported_source
    (second.execute environment reference (first.execute environment reference state))
    (fun history => (history.1, (history.2.1.1, (history.2.1.2, history.2.2))))
    result positive
  obtain ⟨middleLabel, middlePositive, secondSame⟩ :=
    secondSource reference (first.execute environment reference state) nested nestedPositive
  obtain ⟨original, originalPositive, firstSame⟩ :=
    firstSource reference state middleLabel middlePositive
  exact ⟨original, originalPositive,
    sourceLabels_seq firstPush secondPush firstPath secondPath
      original middleLabel nested result firstSame secondSame finalSame⟩

/-- One real zero preparation appends its owned Store entry and unique path. -/
private lemma prepareZero_sourceRecord {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {count : Nat} (key : StorageKey)
    (layout : QuantumLayout count) (fresh : key ∉ ctx.keys)
    (disjoint : List.Disjoint layout.identities ctx.physicalIdx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment) :
    HasSourceRecord
      (Circuit.prepareZero (gates := gates) (oracles := oracles)
        (operations := operations) (classicalOracles := services) ctx key layout fresh disjoint)
      environment (fun store => store.pushOwnedLayout key layout fresh disjoint) () := by
  intro reference history historyFinite state result positive
  exact Circuit.prepareZero_supported_source key layout fresh disjoint
    environment reference state result positive

/-- Sequential zero preparations keep their two actual owned entries and two paths. -/
private lemma two_preparations_supported_source {gates : GateModel} {oracles : OracleModel}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}
    {ctx : RuntimeCtx .quantum} {firstCount secondCount : Nat}
    (firstKey : StorageKey) (firstLayout : QuantumLayout firstCount)
    (firstFresh : firstKey ∉ ctx.keys)
    (firstDisjoint : List.Disjoint firstLayout.identities ctx.physicalIdx)
    (secondKey : StorageKey) (secondLayout : QuantumLayout secondCount)
    (secondFresh : secondKey ∉
      (ctx.addOwnedLayout firstKey firstLayout firstFresh firstDisjoint).keys)
    (secondDisjoint : List.Disjoint secondLayout.identities
      (ctx.addOwnedLayout firstKey firstLayout firstFresh firstDisjoint).physicalIdx)
    (environment : (ExecutionModel.quantum gates oracles operations services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (result : Store
      ((ctx.addOwnedLayout firstKey firstLayout firstFresh firstDisjoint).addOwnedLayout
        secondKey secondLayout secondFresh secondDisjoint) ×
        (services.HiddenState × (History × (Unit × Unit))))
    (positive : 0 < ((((Circuit.prepareZero (gates := gates) (oracles := oracles)
      (operations := operations) (classicalOracles := services)
      ctx firstKey firstLayout firstFresh firstDisjoint).seq
        (Circuit.prepareZero _ secondKey secondLayout secondFresh secondDisjoint)).execute
          environment Reference state).block result).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      ((original.1.pushOwnedLayout firstKey firstLayout firstFresh firstDisjoint).pushOwnedLayout
        secondKey secondLayout secondFresh secondDisjoint,
          (original.2.1, (original.2.2, ((), ())))) = result := by
  exact sourceRecord_seq
    (Circuit.prepareZero (gates := gates) (oracles := oracles)
      (operations := operations) (classicalOracles := services)
      ctx firstKey firstLayout firstFresh firstDisjoint)
    (Circuit.prepareZero _ secondKey secondLayout secondFresh secondDisjoint)
    environment
    (fun store => store.pushOwnedLayout firstKey firstLayout firstFresh firstDisjoint)
    (fun store => store.pushOwnedLayout secondKey secondLayout secondFresh secondDisjoint) () ()
    (prepareZero_sourceRecord firstKey firstLayout firstFresh firstDisjoint environment)
    (prepareZero_sourceRecord secondKey secondLayout secondFresh secondDisjoint environment)
    Reference state result positive

variable (base : RuntimeCtx .quantum) (w : Nat) (empty : base.quantumWires = [])
  (windowKey : StorageKey) (windowFresh : windowKey ∉ base.keys)
  (prefixKey : StorageKey)
  (prefixFresh : prefixKey ∉ (windowCtx base w empty windowKey windowFresh).keys)

/-- The original structural input is lifted through exactly the two actual owned entries. -/
def callerInput {shape : CShape} (input : CInputRef base shape) :
    CInputRef (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh) shape :=
  (input.underOwnedLayout windowKey (windowLayout w).toQuantum windowFresh
    (window_disjoint base w empty)).underOwnedLayout prefixKey (Prepared.layout w)
      prefixFresh (prefix_disjoint base w empty windowKey windowFresh)

/-- Both preparations keep the real classical source block and append their true paths. -/
lemma code_supported_source (services : ClassicalOracleModel)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (result : Store (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh) ×
      (services.HiddenState ×
        (History × (code base w empty windowKey windowFresh prefixKey prefixFresh services).Path)))
    (positive : 0 < (((code base w empty windowKey windowFresh prefixKey prefixFresh
      services).execute environment Reference state).block result).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      (((original.1.pushOwnedLayout windowKey (windowLayout w).toQuantum windowFresh
          (window_disjoint base w empty)).pushOwnedLayout prefixKey (Prepared.layout w)
            prefixFresh (prefix_disjoint base w empty windowKey windowFresh)),
        (original.2.1, (original.2.2, ((), ())))) = result := by
  exact two_preparations_supported_source
    (gates := AlgorithmGate.model) (oracles := .empty)
    (operations := BitWord.model) (services := services)
    windowKey (windowLayout w).toQuantum windowFresh (window_disjoint base w empty)
    prefixKey (Prepared.layout w) prefixFresh
    (prefix_disjoint base w empty windowKey windowFresh)
    environment Reference state result positive

/-- A whole structural input read comes from the same real supported caller block. -/
lemma code_supported_read (services : ClassicalOracleModel)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State base Reference (services.HiddenState × History))
    (result : Store (completeCtx base w empty windowKey windowFresh prefixKey prefixFresh) ×
      (services.HiddenState ×
        (History × (code base w empty windowKey windowFresh prefixKey prefixFresh services).Path)))
    (positive : 0 < (((code base w empty windowKey windowFresh prefixKey prefixFresh
      services).execute environment Reference state).block result).mass) :
    ∃ original, 0 < (state.block original).mass ∧
      ∀ {shape : CShape} (input : CInputRef base shape),
        result.1.read (callerInput base w empty windowKey windowFresh prefixKey prefixFresh
          input) = original.1.read input := by
  obtain ⟨original, originalPositive, same⟩ := code_supported_source base w empty
    windowKey windowFresh prefixKey prefixFresh services environment Reference state result positive
  refine ⟨original, originalPositive, ?_⟩
  intro shape input
  rw [← same]
  exact source_read base w empty windowKey windowFresh prefixKey prefixFresh input original.1

end

end Initialization

end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.RuntimeBank
