/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Core.Algorithm.Unitary.Endpoint
public import QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import QuantumAlg.Util.Entrypoint.Bootstrap
import all QuantumAlg.Core.Algorithm.Unitary.Endpoint
import all QuantumAlg.Core.Execution.Context.Layout.Unitary
import all QuantumAlg.Core.Execution.Context.Layout.Unitary.Size
import all QuantumAlg.Core.Execution.Context.Layout
import all QuantumAlg.Core.Base.Accounting.Context

/-!
# Complete execution of a supplied owned quantum interface

The input context owns exactly the supplied physical layout. Equal-wire
placement changes only the dependent carrier, retaining the actual native
construction, event counts and depth. All supplied systems remain live.
-/

namespace QuantumAlg.UnitaryExecution.Owned
noncomputable section

variable {gates : GateModel} {oracles : OracleModel} {width : Nat}

/-- One supplied owned layout; every physical system is retained in the final output. -/
public def context (layout : QuantumLayout width) : RuntimeCtx .quantum :=
  RuntimeCtx.empty.addOwnedLayout ⟨0⟩ layout (by decide)
    (by simp only [RuntimeCtx.runtimeCtx_empty_physicalIdx, List.disjoint_nil_right])

private lemma sameWires (layout : QuantumLayout width) :
    layout.wires = (context layout).quantumLayout.wires := by
  rw [RuntimeCtx.quantumLayout_wires]
  change layout.wires = layout.wires ++ []
  exact (List.append_nil _).symm

/-- The independent mathematical operator in the complete owned context. -/
public def target {layout : QuantumLayout width} (operator : UnitaryOperator layout.register) :
    UnitaryOperator (context layout).register :=
  UnitaryOperator.reindex
    (Execution.basisOfEqualWires layout (context layout).quantumLayout (sameWires layout)) operator

/-- Preserve the actual word when placing it in the equal-wire owned context. -/
public def program {layout : QuantumLayout width}
    (word : UnitaryCircuit gates oracles layout) :
    UnitaryCircuit gates oracles (context layout).quantumLayout :=
  Execution.unitaryOfEqualWires layout (context layout).quantumLayout (sameWires layout) word

/-- The actual owned placement contributes one embedding node. -/
public lemma program_size {layout : QuantumLayout width}
    (word : UnitaryCircuit gates oracles layout) :
    (program word).size = 1 + word.size :=
  Execution.unitaryOfEqualWires_size layout (context layout).quantumLayout (sameWires layout) word

/-- **Input.** An arbitrary normalized state on the supplied owned quantum layout.
**Output.** Every supplied system, transformed by the specified operator.
**Resource budget.** Independent event, static size and time limits;
exactly the supplied live layout.
**Success.** Exact action on the full joint state, including any external reference.
**Source.** Complete-state unitary execution and equal-physical-wire placement. -/
public def problem {layout : QuantumLayout width}
    (operator : oracles.Interpretation → UnitaryOperator layout.register)
    (events : ResourcePool (.quantum gates oracles)) (limit sizeLimit : Nat) :
    Problem (.quantum gates oracles) (context layout) (context layout) .unit :=
  UnitaryExecution.problem (fun environment => target (operator environment))
    { events := events
      resident := SpacePool.ofQuantumLayout layout
      auxiliary := SpacePool.ofQuantumLayout layout
      codeSize := sizeLimit }
    limit

/-- Complete output of the actual placed native construction. -/
public def algorithm {layout : QuantumLayout width} (word : UnitaryCircuit gates oracles layout) :
    Algorithm (.quantum gates oracles) (context layout) (context layout) .unit :=
  UnitaryExecution.algorithm (program word)

/-- Exact operator equality and native bounds certify the whole owned-interface execution. -/
@[entrypoint_exempt "Certifies a supplied circuit from its operator equality and resource bounds."]
public theorem main {layout : QuantumLayout width}
    (operator : oracles.Interpretation → UnitaryOperator layout.register)
    (events : ResourcePool (.quantum gates oracles)) (limit sizeLimit : Nat)
    (word : UnitaryCircuit gates oracles layout)
    (same : ∀ environment, word.matrix environment = operator environment)
    (cost : word.eventCost ≤ events)
    (depth : word.evaluatedEventDepth (fun _ => 1) ≤ limit)
    (staticSize : 2 + word.size ≤ sizeLimit) :
    Algorithm.Solves (algorithm word) (problem operator events limit sizeLimit) := by
  apply UnitaryExecution.algorithm_solves
  · intro environment
    rw [program, Execution.unitaryOfEqualWires_matrix, same]
    rfl
  · rfl
  · rfl
  · exact cost
  · simp only [context, RuntimeCtx.residentSpace_addOwnedLayout,
      RuntimeCtx.residentSpace_empty, add_zero, le_refl]
  · simp only [context, RuntimeCtx.auxiliarySpace_addOwnedLayout,
      RuntimeCtx.auxiliarySpace_empty, add_zero, le_refl]
  · exact (DepthExpr.depthEval_mono Resource.Event.quantumDuration_le_one _).trans depth
  · change 1 + (program word).size ≤ sizeLimit
    rw [program_size]
    omega

end
end QuantumAlg.UnitaryExecution.Owned
