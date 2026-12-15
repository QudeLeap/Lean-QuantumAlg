/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Order.Preparation.Runtime.NativeModel
import all QuantumAlg.Core.Base.Depth.Transform
import all QuantumAlg.Core.Base.UnitaryCircuit.Size

/-! # Lift the original native event and depth proofs through the ratio declaration -/

namespace QuantumAlg.AlgorithmGate.Ratio

noncomputable section

variable {numeratorWidth denominatorWidth : Nat} {oracles : OracleModel}
    {count : Nat} {layout : QuantumLayout count}
    {operations : ClassicalOpModel} {services : ClassicalOracleModel}

/-- The same original native and query coordinates label the included unitary tree. -/
def includeEvent :
    Resource.Event (.quantum AlgorithmGate.model oracles operations services) →
      Resource.Event (.quantum (model numeratorWidth denominatorWidth) oracles operations services)
  | .gate coordinate => .gate coordinate
  | .oracle coordinate => .oracle coordinate
  | .preparation dimension => .preparation dimension
  | .measurement dimension => .measurement dimension
  | .classicalOperation coordinate => .classicalOperation coordinate
  | .classicalQuery coordinate => .classicalQuery coordinate

private lemma includeSequence_eventDepth
    (word : UnitarySequence AlgorithmGate.model oracles layout) :
    (includeSequence (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).eventDepth operations services =
      DepthExpr.mapSchedule false includeEvent (word.eventDepth operations services) := by
  induction word with
  | id => rfl
  | leaf atom => cases atom <;> rfl
  | seq first second firstEq secondEq =>
    simp only [includeSequence, UnitarySequence.eventDepth, DepthExpr.mapSchedule,
      firstEq, secondEq]
  | embed placement body bodyEq =>
    simp only [includeSequence, UnitarySequence.eventDepth, bodyEq]
  | parallel first second firstPlacement secondPlacement separate firstEq secondEq =>
    simp only [includeSequence, UnitarySequence.eventDepth, DepthExpr.mapSchedule,
      firstEq, secondEq, Bool.false_eq_true, ite_false]
  | iterate count body bodyEq =>
    simp only [includeSequence, UnitarySequence.eventDepth, DepthExpr.mapSchedule, bodyEq]
  | indexedProduct name count first step firstEq stepEq =>
    simp only [includeSequence, UnitarySequence.eventDepth, DepthExpr.mapSchedule,
      firstEq, stepEq]
  | macroCall name body bodyEq =>
    simp only [includeSequence, UnitarySequence.eventDepth, bodyEq]

lemma includeWord_eventDepth (word : UnitaryCircuit AlgorithmGate.model oracles layout) :
    (includeWord (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).eventDepth operations services =
      DepthExpr.mapSchedule false includeEvent (word.eventDepth operations services) :=
  includeSequence_eventDepth word.sequence

private lemma includeSequence_eventTrace
    (word : UnitarySequence AlgorithmGate.model oracles layout) :
    (includeSequence (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).eventTrace operations services =
      (word.eventTrace operations services).map includeEvent := by
  induction word with
  | id => rfl
  | leaf atom => cases atom <;> rfl
  | seq first second firstEq secondEq
  | parallel first second _ _ _ firstEq secondEq =>
    simp only [includeSequence, UnitarySequence.eventTrace, firstEq, secondEq, List.map_append]
  | embed placement body bodyEq
  | macroCall name body bodyEq =>
    simp only [includeSequence, UnitarySequence.eventTrace, bodyEq]
  | iterate count body bodyEq =>
    simp only [includeSequence, UnitarySequence.eventTrace, bodyEq, List.map_flatten,
      List.map_replicate]
  | indexedProduct name count first step firstEq stepEq =>
    simp only [includeSequence, UnitarySequence.eventTrace, firstEq, stepEq, List.map_append,
      List.map_flatten, List.map_ofFn, Function.comp_def]

lemma includeWord_eventTrace (word : UnitaryCircuit AlgorithmGate.model oracles layout) :
    (includeWord (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).eventTrace operations services =
      (word.eventTrace operations services).map includeEvent :=
  includeSequence_eventTrace word.sequence

private lemma includeEvent_injective :
    Function.Injective (includeEvent (numeratorWidth := numeratorWidth)
      (denominatorWidth := denominatorWidth) (oracles := oracles) (operations := operations)
      (services := services)) := by
  intro left right same
  cases left <;> cases right <;> simp_all [includeEvent]

/-- Every old resource coordinate has exactly its original multiplicity. -/
lemma includeWord_event_count (word : UnitaryCircuit AlgorithmGate.model oracles layout)
    (event : Resource.Event (.quantum AlgorithmGate.model oracles operations services)) :
    ResourcePool.count
        (includeEvent (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
          event)
        ((includeWord word).eventCost operations services) =
      ResourcePool.count event (word.eventCost operations services) := by
  rw [← UnitaryCircuit.ofList_eventTrace_eq_eventCost
    (includeWord (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word) operations services,
    ← UnitaryCircuit.ofList_eventTrace_eq_eventCost word operations services,
    includeWord_eventTrace]
  exact Multiset.count_map_eq_count' includeEvent
    (ResourcePool.ofList (word.eventTrace operations services))
    includeEvent_injective event

private lemma includeSequence_size (word : UnitarySequence AlgorithmGate.model oracles layout) :
    (includeSequence (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).size = word.size := by
  induction word
  case leaf atom => cases atom <;> rfl
  all_goals simp only [includeSequence, UnitarySequence.size, *]

lemma includeWord_size (word : UnitaryCircuit AlgorithmGate.model oracles layout) :
    (includeWord (numeratorWidth := numeratorWidth) (denominatorWidth := denominatorWidth)
      word).size = word.size :=
  includeSequence_size word.sequence

end

end QuantumAlg.AlgorithmGate.Ratio
