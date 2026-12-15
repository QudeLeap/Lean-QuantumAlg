/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage.Macros
import all QuantumAlg.Core.Base.UnitaryCircuit.Sequence

/-! # Literal native coordinates for one actual declared Fourier member -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

private def readoutEvent {gates : GateModel} {oracles : OracleModel}
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    Resource.Event (.quantum gates oracles) →
      Resource.Event (.quantum gates oracles operations services)
  | .gate coordinate => .gate coordinate
  | .oracle coordinate => .oracle coordinate
  | .preparation dimension => .preparation dimension
  | .measurement dimension => .measurement dimension
  | .classicalOperation impossible => nomatch impossible
  | .classicalQuery impossible => nomatch impossible

private def readoutLift {gates : GateModel} {oracles : OracleModel}
    (operations : ClassicalOpModel) (services : ClassicalOracleModel) :
    ResourcePool (.quantum gates oracles) →+
      ResourcePool (.quantum gates oracles operations services) where
  toFun := Multiset.map (readoutEvent operations services)
  map_zero' := Multiset.map_zero _
  map_add' := Multiset.map_add _

private lemma eventCost_with_classical {gates : GateModel} {oracles : OracleModel}
    (operations : ClassicalOpModel) (services : ClassicalOracleModel)
    {width : Nat} {layout : QuantumLayout width}
    (sequence : UnitarySequence gates oracles layout) :
    sequence.eventCost operations services =
      readoutLift operations services sequence.eventCost := by
  induction sequence with
  | id => simp only [UnitarySequence.eventCost, map_zero]
  | leaf atom => cases atom <;> rfl
  | seq _ _ left right => simp only [UnitarySequence.eventCost, left, right, map_add]
  | embed _ _ body => exact body
  | parallel _ _ _ _ _ left right =>
      simp only [UnitarySequence.eventCost, left, right, map_add]
  | iterate _ _ body => simp only [UnitarySequence.eventCost, body, map_nsmul]
  | indexedProduct _ _ _ _ initial step =>
      simp only [UnitarySequence.eventCost, initial, step, map_add, map_sum]
  | macroCall _ _ body => exact body

private lemma readoutCost (N : Nat) (params : ShortDLP.RegisterParameters) :
    let execution := ExecutionModel.quantum AlgorithmGate.model
      (ShortDLP.DeclaredStage.oracle N params)
    (ShortDLP.DeclaredStage.readout N params).eventCost =
      ResourcePool.singleton (model := execution) (.gate .singleQubit)
        (ShortDLP.firstBits params + params.ell +
          3 * ((ShortDLP.firstBits params).choose 2 + params.ell.choose 2)) +
      ResourcePool.singleton (model := execution) (.gate .cnot)
        (2 * ((ShortDLP.firstBits params).choose 2 + params.ell.choose 2) +
          3 * (ShortDLP.firstBits params / 2 + params.ell / 2)) := by
  apply Multiset.ext.mpr
  intro event
  change ResourcePool.count event _ = ResourcePool.count event _
  rw [ShortDLP.DeclaredStage.declaredStage_readout_nativeCount]
  simp only [ResourcePool.count_add, ResourcePool.count_singleton]
  split_ifs <;> simp

/-- The original member pool contains the entire native Fourier word and declared query. -/
lemma memberEventBudget_eq_literal (N : Nat) :
    let q := Nat.clog 2 N
    let m := q / 2 + 1
    let ell := (m + 1) / 2
    let first := ell + m
    let measured := first + ell
    let choices := first.choose 2 + ell.choose 2
    memberEventBudget N =
      ResourcePool.scale measured
        (ResourcePool.singleton (model := model N) (.gate .singleQubit)) +
        (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
          (ResourcePool.singleton (model := model N) (.gate .singleQubit) (measured + 3 * choices) +
            ResourcePool.singleton (model := model N) (.gate .cnot)
              (2 * choices + 3 * (first / 2 + ell / 2)))) +
        (measured • ResourcePool.singleton (model := model N) (.measurement (2 : ℕ+)) +
          ResourcePool.singleton (model := model N)
            (.classicalOperation (.nominalEncoding (.packFiniteBits measured)))) := by
  let params := Native.parameters N
  have prep : (ShortDLP.DeclaredStage.prepare N params).eventCost =
      (ShortDLP.firstBits params + params.ell) •
        ResourcePool.singleton
          (model := .quantum AlgorithmGate.model (ShortDLP.DeclaredStage.oracle N params))
          (.gate .singleQubit) := by
    rw [ShortDLP.DeclaredStage.prepare, UnitaryCircuit.unitaryCircuit_onBinaryPrefix_eventCost]
    exact Gate.HadamardLayer.hadamardLayer_circuit_eventCost _ _
  rw [memberEventBudget]
  change (ShortDLP.DeclaredStage.prepare N params).sequence.eventCost BitWord.model .empty +
    (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
      (ShortDLP.DeclaredStage.readout N params).sequence.eventCost BitWord.model .empty) + _ = _
  rw [eventCost_with_classical BitWord.model .empty
        (ShortDLP.DeclaredStage.prepare N params).sequence,
    eventCost_with_classical BitWord.model .empty
      (ShortDLP.DeclaredStage.readout N params).sequence]
  change readoutLift BitWord.model .empty (ShortDLP.DeclaredStage.prepare N params).eventCost +
    (ResourcePool.singleton (model := model N) (.oracle .groupOperation) +
      readoutLift BitWord.model .empty (ShortDLP.DeclaredStage.readout N params).eventCost) + _ = _
  rw [prep, readoutCost, map_nsmul, map_add]
  simp only [readoutLift, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ResourcePool.singleton,
    Multiset.map_replicate, readoutEvent]
  rfl

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
