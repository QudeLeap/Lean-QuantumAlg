/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Selected.Program
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.ClassicalLedger
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Quantum.Counts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Quantum.Time
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Compatibility.Space
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Resources

import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage.Duration

/-! # Quantum coordinate preservation and paid classical overhead on the selected stage -/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

/-- Independent native event allowance of the real selected stage at every public modulus. -/
def compatibleSelectedEvents (N : Nat) : ResourcePool (model N) :=
  if 1 < N then normalizedStageEvents N else originalUnitaryEvents N

/-- An independent duration includes paid classical arithmetic when N is nontrivial. -/
def compatibleSelectedDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  if 1 < N then normalizedStageDuration N duration else
    ShortDLP.DeclaredStage.preparationDuration (Native.parameters N)
      (duration (.gate .singleQubit)) + (duration (.oracle .groupOperation) +
        ShortDLP.DeclaredStage.readoutDuration (Native.parameters N)
          (duration (.gate .singleQubit)) (duration (.gate .cnot)))

/-- Degenerate moduli select a single original member and require no reusable classical scratch. -/
def compatibleSelectedScratch (N : Nat) : SpacePool .quantum :=
  if 1 < N then normalizedStageScratch N else 0

private lemma originalMember_pool {ctx : RuntimeCtx .quantum} {N : Nat}
    (wires : ctx.quantumWires = (Native.layout N).wires) (parameter : (ParameterShape N).Value) :
    ResourcePool.ofList ((Native.declaredMember N wires parameter).eventTrace BitWord.model
      .empty) = originalUnitaryEvents N := by
  exact (UnitaryCircuit.ofList_eventTrace_eq_eventCost
    (Native.declaredMember N wires parameter) BitWord.model .empty).trans rfl

private lemma originalMember_duration (N : Nat) (duration : Resource.Event (model N) → Nat) :
    DepthExpr.depthEval duration ((canonicalPrep N).eventDepth BitWord.model .empty) +
      (duration (.oracle .groupOperation) +
        DepthExpr.depthEval duration ((canonicalReadout N).eventDepth BitWord.model .empty)) =
    ShortDLP.DeclaredStage.preparationDuration (Native.parameters N)
      (duration (.gate .singleQubit)) + (duration (.oracle .groupOperation) +
        ShortDLP.DeclaredStage.readoutDuration (Native.parameters N)
          (duration (.gate .singleQubit)) (duration (.gate .cnot))) := by
  have prepared :=
    ShortDLP.DeclaredStage.prepare_duration N (Native.parameters N) BitWord.model .empty duration
  have readout :=
    ShortDLP.DeclaredStage.readout_duration N (Native.parameters N) BitWord.model .empty duration
  exact congrArg₂ Nat.add prepared
    (congrArg (fun readoutTime : Nat => duration (.oracle .groupOperation) + readoutTime) readout)

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (parameter : CInputRef base (ParameterShape N))

private abbrev compatibleContext := Native.context base noQuantum N

private abbrev normalizedSelected : Circuit (model N)
    (compatibleContext base noQuantum N) (compatibleContext base noQuantum N) :=
  normalizedStage ((Native.nativeOracle_context_wires base noQuantum N).symm.trans
    (compatibleContext base noQuantum N).quantumLayout_wires.symm)
      (Native.liftInput base noQuantum N parameter)

private abbrev fixedSelected : Circuit (model N)
    (compatibleContext base noQuantum N) (compatibleContext base noQuantum N) :=
  .unitary (Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
    (Native.zeroParameter N))

private lemma selectedCases
    (result : Circuit (model N) (compatibleContext base noQuantum N)
      (compatibleContext base noQuantum N) → Prop)
    (large : 1 < N → result (normalizedSelected base noQuantum N parameter))
    (small : ¬ 1 < N → result (fixedSelected base noQuantum N)) :
    result (compatibleSelected base noQuantum N parameter) := by
  unfold compatibleSelected
  by_cases legal : 1 < N
  · rw [ite_eq_left legal]
    exact large legal
  · rw [ite_eq_right legal]
    exact small legal

/-- Every selected path has the original quantum multiplicity at each nonclassical coordinate. -/
lemma compatibleSelected_quantumCount (event : Resource.Event (model N))
    (nonClassical : ∀ coordinate, event ≠ .classicalOperation coordinate) :
    ∀ path : (compatibleSelected base noQuantum N parameter).Path,
      ResourcePool.count event
        ((compatibleSelected base noQuantum N parameter).resourcePool path) =
        ResourcePool.count event (originalUnitaryEvents N) := by
  refine selectedCases base noQuantum N parameter
    (fun code => ∀ path : code.Path, ResourcePool.count event (code.resourcePool path) =
      ResourcePool.count event (originalUnitaryEvents N)) ?_ ?_
  · exact fun _ path => normalizedStage_quantumCount event _ _ nonClassical path
  · intro _ path
    change ResourcePool.count event (ResourcePool.ofList
      ((Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
        (Native.zeroParameter N)).eventTrace BitWord.model .empty)) = _
    rw [originalMember_pool]

/-- The actual charged pool and dependence respect the same independent classical allowance. -/
lemma compatibleSelected_accounted (duration : Resource.Event (model N) → Nat) :
    ∀ path : (compatibleSelected base noQuantum N parameter).Path,
      (compatibleSelected base noQuantum N parameter).resourcePool path ≤
        compatibleSelectedEvents N ∧
        (compatibleSelected base noQuantum N parameter).depth duration path ≤
          compatibleSelectedDuration N duration := by
  refine selectedCases base noQuantum N parameter
    (fun code => ∀ path : code.Path, code.resourcePool path ≤ compatibleSelectedEvents N ∧
      code.depth duration path ≤ compatibleSelectedDuration N duration) ?_ ?_
  · intro legal path
    rw [compatibleSelectedEvents, compatibleSelectedDuration, ite_eq_left legal, ite_eq_left legal]
    exact normalizedStage_accounted _ _ duration path
  · intro small path
    rw [compatibleSelectedEvents, compatibleSelectedDuration, ite_eq_right small,
      ite_eq_right small]
    constructor
    · exact (originalMember_pool (Native.nativeOracle_context_wires base noQuantum N)
        (Native.zeroParameter N)).le
    · apply le_of_eq
      change DepthExpr.depthEval duration
        ((Native.declaredMember N (Native.nativeOracle_context_wires base noQuantum N)
          (Native.zeroParameter N)).eventDepth BitWord.model .empty) = _
      rw [Native.declaredMember, unitaryOfEqualWires_depth]
      unfold ShortDLP.DeclaredStage.circuit
      change DepthExpr.depthEval duration ((canonicalPrep N).eventDepth BitWord.model .empty) +
        (duration (.oracle .groupOperation) +
          DepthExpr.depthEval duration ((canonicalReadout N).eventDepth BitWord.model .empty)) = _
      exact originalMember_duration N duration

/-- The actual resident and auxiliary peaks add only the new scoped classical storage. -/
lemma compatibleSelected_space_le :
    ∀ path : (compatibleSelected base noQuantum N parameter).Path,
      (compatibleSelected base noQuantum N parameter).peakResidentSpace path ≤
        compatibleSelectedScratch N + (compatibleContext base noQuantum N).residentSpace ∧
      (compatibleSelected base noQuantum N parameter).peakAuxiliarySpace path ≤
        compatibleSelectedScratch N + (compatibleContext base noQuantum N).auxiliarySpace := by
  refine selectedCases base noQuantum N parameter
    (fun code => ∀ path : code.Path, code.peakResidentSpace path ≤
      compatibleSelectedScratch N + (compatibleContext base noQuantum N).residentSpace ∧
        code.peakAuxiliarySpace path ≤
          compatibleSelectedScratch N + (compatibleContext base noQuantum N).auxiliarySpace) ?_ ?_
  · intro legal path
    rw [compatibleSelectedScratch, ite_eq_left legal]
    exact normalizedStage_space_le _ _ path
  · intro small path
    rw [compatibleSelectedScratch, ite_eq_right small, zero_add, zero_add]
    exact ⟨(SpacePool.max_zero _).le, (SpacePool.max_zero _).le⟩

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
