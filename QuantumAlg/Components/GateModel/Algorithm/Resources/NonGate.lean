/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Components.GateModel.Algorithm.Resources.Hybrid
import all QuantumAlg.Core.Execution.Composition.Resources
import all QuantumAlg.Core.Execution.Trace

/-! # Composing literal event bounds independent of the native gate budget -/

namespace QuantumAlg.AlgorithmGate

open Execution

noncomputable section

variable {ops : ClassicalOpModel} {services : ClassicalOracleModel} {allocate : Bool}
  {pre mid post : RuntimeCtx .quantum}

private abbrev nativeModel (ops : ClassicalOpModel) (services : ClassicalOracleModel) :=
  ExecutionModel.quantum AlgorithmGate.model OracleModel.empty ops services

/-- Each original coordinate other than a native gate is charged separately, on every path. -/
def NonGateBound (code : Circuit (nativeModel ops services) pre post allocate)
    (budget : ResourcePool (nativeModel ops services)) : Prop :=
  ∀ event, nonGateEvent event → ∀ path,
    ResourcePool.count event (code.resourcePool path) ≤ ResourcePool.count event budget

namespace NonGateBound

variable {first : Circuit (nativeModel ops services) pre mid allocate}
  {last : Circuit (nativeModel ops services) mid post allocate}
  {a b : ResourcePool (nativeModel ops services)}

lemma seq (left : NonGateBound first a) (right : NonGateBound last b) :
    NonGateBound (first.seq last) (a + b) := by
  intro event valid path
  rw [Circuit.resourcePool_count_seq, ResourcePool.count_add]
  exact Nat.add_le_add (left event valid path.1) (right event valid path.2)

lemma after_zero (left : NonGateBound first 0) (right : NonGateBound last b) :
    NonGateBound (first.seq last) b := by
  simpa only [zero_add] using left.seq right

lemma before_zero (left : NonGateBound first a) (right : NonGateBound last 0) :
    NonGateBound (first.seq last) a := by
  simpa only [add_zero] using left.seq right

lemma embed {ctx caller : RuntimeCtx .quantum}
    {code : Circuit (nativeModel ops services) ctx ctx false}
    (bounded : NonGateBound code a) (placement : ContextEmbedding ctx caller) :
    NonGateBound (Circuit.embed (allowAllocation := allocate) placement code) a := by
  intro event valid path
  rw [Circuit.resourcePool_embed]
  exact bounded event valid path

lemma of_pool (all : ∀ path, first.resourcePool path ≤ a) : NonGateBound first a :=
  fun event _ path => ResourcePool.le_iff_count.mp (all path) event

lemma of_filter (all : ∀ path, nonGateEnvelope (first.resourcePool path) ≤ nonGateEnvelope a) :
    NonGateBound first a := by
  intro event valid path
  have bound := ResourcePool.le_iff_count.mp (all path) event
  simpa only [count_nonGateEnvelope, ite_eq_left valid] using bound

lemma filter_le (bounded : NonGateBound first a) (path : first.Path) :
    nonGateEnvelope (first.resourcePool path) ≤ nonGateEnvelope a := by
  apply ResourcePool.le_iff_count.mpr
  intro event
  rw [count_nonGateEnvelope, count_nonGateEnvelope]
  split
  · exact bounded event ‹_› path
  · exact le_rfl

lemma pure (body : UnitaryCircuit model .empty pre.quantumLayout) :
    NonGateBound (Circuit.unitary (operations := ops) (classicalOracles := services)
      (allowAllocation := allocate) body) 0 := by
  intro event valid path
  have empty := congrArg (ResourcePool.count event)
    (nonGateEnvelope_unitary (operations := ops) (services := services) body)
  rw [count_nonGateEnvelope, ite_eq_left valid] at empty
  change ResourcePool.count event (ResourcePool.ofList (body.eventTrace ops services)) ≤ _
  rw [UnitaryCircuit.ofList_eventTrace_eq_eventCost body ops services]
  exact empty.le

end NonGateBound

end

end QuantumAlg.AlgorithmGate
