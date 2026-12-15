/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Scope.Accounting
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.StoredOperands.Observation
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Readouts
import all QuantumAlg.Algorithms.Factoring.EkeraHastadStyle.QueryModel.Native.Declared.Resources.Sample.Budget
import all QuantumAlg.Primitives.ShortDLP.Oracle.Stage.Duration

/-!
# Original observation allowances plus the actual operand preparation

The original terminal measurement, paid pack, and same physical reset retain
their declared accounting. The only extra allowance at one observation is
its actual classical operand preparation before the original group query.
-/

namespace QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands

open Execution

noncomputable section

variable (base : RuntimeCtx .quantum) (noQuantum : base.quantumWires = []) (N : Nat)
    (modulus : CInputRef base (.unsignedWord (arithmeticBits N + 1)))
    (parameter : CInputRef base (ParameterShape N))

private abbrev terminalEvents (N : Nat) : ResourcePool (model N) :=
  measurementBits N • ResourcePool.singleton (model := model N) (.measurement (2 : ℕ+)) +
    ResourcePool.singleton (model := model N)
      (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))

private abbrev terminalDuration (N : Nat) (duration : Resource.Event (model N) → Nat) : Nat :=
  measurementBits N * duration (.measurement (2 : ℕ+)) +
     duration (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))

private lemma observation_pool_append
    (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).resourcePool path =
      (sampleStage base noQuantum N modulus parameter).resourcePool path.1 + terminalEvents N := by
  change (sampleStage base noQuantum N modulus parameter).resourcePool path.1 +
    (ResourcePool.ofList ((Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model) (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).eventTrace path.2.1) +
      ResourcePool.singleton (model := model N)
        (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))) = _
  rw [readouts_events, ResourcePool.ofList_replicate]
  rfl

private lemma observation_depth_append (duration : Resource.Event (model N) → Nat)
    (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).depth duration path =
      (sampleStage base noQuantum N modulus parameter).depth duration path.1 +
        terminalDuration N duration := by
  change (sampleStage base noQuantum N modulus parameter).depth duration path.1 +
    ((Circuit.measurementSequence (allowAllocation := true)
      (gates := AlgorithmGate.model) (oracles := ShortDLP.declaredModel N (Native.parameters N))
      (operations := BitWord.model) (readouts base noQuantum N)).depth duration path.2.1 +
      duration (.classicalOperation (.nominalEncoding (.packFiniteBits (measurementBits N))))) = _
  rw [readouts_depth]

/-- Every actual observation path meets the old native allowance plus its explicit paid setup. -/
lemma sampleBody_pool_le (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).resourcePool path ≤
      memberEventBudget N + setupEventBudget N := by
  have stage := (scopedStage_accounted (bankWires base noQuantum N)
    (Native.liftInput base noQuantum N modulus) (Native.liftInput base noQuantum N parameter)
    (fun _ => 0) path.1).1
  rw [observation_pool_append]
  refine (add_le_add stage le_rfl).trans_eq ?_
  unfold stageEventBudget memberEventBudget terminalEvents canonicalPrep canonicalReadout
  ac_rfl

/-- Under any durations the actual observation keeps the original schedule plus paid setup. -/
lemma sampleBody_depth_le (duration : Resource.Event (model N) → Nat)
    (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).depth duration path ≤
      memberDuration N duration + setupDuration N duration := by
  have stage := (scopedStage_accounted (bankWires base noQuantum N)
    (Native.liftInput base noQuantum N modulus) (Native.liftInput base noQuantum N parameter)
    duration path.1).2
  rw [observation_depth_append]
  refine (Nat.add_le_add_right stage _).trans_eq ?_
  unfold stageDuration memberDuration terminalDuration
  simp only [DepthExpr.depthEval]
  rw [ShortDLP.DeclaredStage.prepare_duration, ShortDLP.DeclaredStage.readout_duration]
  omega

/-- The actual observation retains its old quantum schedule and adds zero quantum time. -/
lemma sampleBody_quantumTime (path : (sampleBody base noQuantum N modulus parameter).Path) :
    (sampleBody base noQuantum N modulus parameter).quantumTime path = stageQuantumTime N := by
  change (sampleBody base noQuantum N modulus parameter).depth Resource.Event.quantumDuration
    path = _
  rw [observation_depth_append]
  have stage := scopedStage_quantumTime (bankWires base noQuantum N)
    (Native.liftInput base noQuantum N modulus) (Native.liftInput base noQuantum N parameter)
    path.1
  change (sampleStage base noQuantum N modulus parameter).depth Resource.Event.quantumDuration
    path.1 = stageQuantumTime N at stage
  rw [stage]
  simp only [terminalDuration, Resource.Event.quantumDuration, Nat.mul_zero, Nat.add_zero]

end

end QuantumAlg.Factoring.EkeraHastadStyle.Canonical.OracleModel.Native.Declared.StoredOperands
