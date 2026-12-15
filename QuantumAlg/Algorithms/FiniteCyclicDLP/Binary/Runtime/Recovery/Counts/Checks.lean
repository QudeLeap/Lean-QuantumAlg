/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Recovery.Floor.Counts
import all QuantumAlg.Algorithms.FiniteCyclicDLP.Binary.Runtime.Group.Resources

/-! # The actual verification commands charge only the original ambient group service -/

namespace QuantumAlg.FiniteCyclicDLP.Binary.Runtime

open Execution ClassicalWorkspace ClassicalRoutines OrderRecovery.Native

noncomputable section

private lemma op_count_nonclassical {model : ExecutionModel} [BitWord.Selected model]
    {ctx : RuntimeCtx model.kind} {input output : CShape} (event : Resource.Event model)
    (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (op : ClassicalOp input output ctx ctx)
    (path : (BitWord.instruction (execution := model) op).Path) :
    ResourcePool.count event ((BitWord.instruction (execution := model) op).resourcePool
      path) = 0 := by
  unfold Circuit.resourcePool
  rw [BitWord.bitWord_instruction_eventTrace, ResourcePool.ofList_cons, ResourcePool.ofList_nil,
    add_zero, ResourcePool.count_singleton]
  exact ite_eq_right (outside _)

private lemma scoped_count_le {model : ExecutionModel} {ctx : RuntimeCtx model.kind}
    (shapes : List CShape)
    (body : ∀ {inner : RuntimeCtx model.kind} (cells : Cells inner shapes), cells.Distinct →
      (transport : Transport ctx inner) → cells.TransportSeparated transport →
        Circuit model inner inner)
    (event : Resource.Event model) (bound : Nat)
    (bounded : ∀ {inner} cells distinct transport separated
      (path : (body (inner := inner) cells distinct transport separated).Path),
      ResourcePool.count event ((body cells distinct transport separated).resourcePool path) ≤
        bound)
    (path : (withCells ctx shapes body).Path) :
    ResourcePool.count event ((withCells ctx shapes body).resourcePool path) ≤ bound :=
  withCellsFrom_property (Transport.id ctx) shapes body
    (fun _ code => ∀ path, ResourcePool.count event (code.resourcePool path) ≤ bound)
    (fun _ _ _ _ _ available => available) bounded path

private lemma service_count_of_wrapped_call {model : ExecutionModel}
    {ctx : RuntimeCtx model.kind} (before call first second : Circuit model ctx ctx)
    (event : Resource.Event model) (path : (before.seq (call.seq (first.seq second))).Path)
    (beforeSilent : ResourcePool.count event (before.resourcePool path.1) = 0)
    (firstSilent : ResourcePool.count event (first.resourcePool path.2.2.1) = 0)
    (secondSilent : ResourcePool.count event (second.resourcePool path.2.2.2) = 0) :
    ResourcePool.count event ((before.seq (call.seq (first.seq second))).resourcePool path) =
      ResourcePool.count event (call.resourcePool path.2.1) := by
  rw [Circuit.resourcePool_count_seq before (call.seq (first.seq second)) event path,
    Circuit.resourcePool_count_seq call (first.seq second) event path.2,
    Circuit.resourcePool_count_seq first second event path.2.2]
  simp only [beforeSilent, firstSilent, secondSilent, Nat.zero_add, Nat.add_zero]

universe u

variable {G : Type u} [Group G] [Fintype G] {geometry : Geometry} {ctx : RuntimeCtx .quantum}

local notation "m" => geometry.model G
local notation "t" => geometry.phaseWidth

private lemma recoverChecks_count_le (inputs : Inputs geometry G ctx)
    (sample : CInputRef ctx (sampleShape geometry)) (refs : AttemptRefs ctx t)
    (event : Resource.Event m) (outside : ∀ coordinate, .classicalOperation coordinate ≠ event)
    (path : (recoverSampleChecks inputs sample refs).Path) :
    ResourcePool.count event ((recoverSampleChecks inputs sample refs).resourcePool path) ≤
      ResourcePool.count event (ResourcePool.singleton (.classicalQuery (model := m) .reset) +
        t • ResourcePool.singleton (.classicalQuery (model := m) .groupOperation) 2 +
        ResourcePool.singleton (.classicalQuery (model := m) .equalityTest)) := by
  let floors := floorIntoCells (model := m) inputs.order sample refs.inverseSuccess refs.candidate
    refs.reconstruction
  let group := groupCheck (gates := AlgorithmGate.Ratio.model 1 (geometry.orderWidth + 1))
    (oracles := geometry.oracleModel) inputs.generator inputs.target
    (.storage refs.candidate.toCStorageRef) refs.powerEqualsTarget
  let first := BitWord.instruction (execution := m) (rawAcceptanceOp refs)
  let second := BitWord.instruction (execution := m) (candidateAcceptanceOp refs)
  have beforeSilent : ResourcePool.count event (floors.resourcePool path.1) = 0 :=
    floorIntoCells_nonclassical_count event outside _ _ _ _ _ path.1
  have firstSilent : ResourcePool.count event (first.resourcePool path.2.2.1) = 0 :=
    op_count_nonclassical event outside _ path.2.2.1
  have secondSilent : ResourcePool.count event (second.resourcePool path.2.2.2) = 0 :=
    op_count_nonclassical event outside _ path.2.2.2
  exact (service_count_of_wrapped_call floors group first second event path beforeSilent
    firstSilent secondSilent).le.trans
      (ResourcePool.le_iff_count.mp (groupCheck_pool_le _ _ _ _ path.2.1) event)

end

end QuantumAlg.FiniteCyclicDLP.Binary.Runtime
