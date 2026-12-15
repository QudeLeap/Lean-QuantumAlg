/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Components.Gates.ClassicalMask.Selector
public import QuantumAlg.Core.Execution.Time
public import QuantumAlg.Core.Base.Accounting.ResourcePool
import all QuantumAlg.Components.Gates.ClassicalMask.Selector
import all QuantumAlg.Core.Execution.Time
import all QuantumAlg.Core.Execution.Trace.Boundary

/-!
# Exact resources of either stored correction selector

Both fixed conditional forms visit the original context and add no cell or
quantum system. Their actual complete paths contain either one native X or
identity, with no copy operation. Both arms remain part of the stored syntax.
-/

namespace QuantumAlg.Gate.ClassicalMask.Selector

noncomputable section

variable {ctx : RuntimeCtx .quantum} (selector : Selector ctx)
  (wire : Fin ctx.systemCount) (qubit : (ctx.quantumLayout.wire wire).dimension = 2)
  (oracles : OracleModel) (operations : ClassicalOpModel) (services : ClassicalOracleModel)

/-- Each actual path selects at most one native X. -/
public lemma selector_xCount_le_one
    (path : (selector.code wire qubit oracles operations services).Path) :
    selector.xCount wire qubit oracles operations services path ≤ 1 := by
  cases selector with
  | bit input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1
  | outcome input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1

/-- The actual trace contains precisely the selected X and no classical copy. -/
public lemma selector_eventTrace
    (path : (selector.code wire qubit oracles operations services).Path) :
    (selector.code wire qubit oracles operations services).eventTrace path =
      List.replicate (selector.xCount wire qubit oracles operations services path)
        (Resource.Event.gate
          (model := .quantum AlgorithmGate.model oracles operations services) .singleQubit) := by
  cases selector with
  | bit input => cases path <;> rfl
  | outcome input => cases path <;> rfl

/-- The existing native branch takes at most one quantum layer. -/
public lemma selector_quantumTime_le_one
    (path : (selector.code wire qubit oracles operations services).Path) :
    (selector.code wire qubit oracles operations services).quantumTime path ≤ 1 := by
  cases selector with
  | bit input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1
  | outcome input =>
      cases path with
      | inl _ => exact Nat.le_refl 1
      | inr _ => exact Nat.zero_le 1

/-- Both arms remain in the original live context without allocating additional storage. -/
public lemma selector_visitedContexts
    (path : (selector.code wire qubit oracles operations services).Path) :
    (selector.code wire qubit oracles operations services).visitedContexts path = [ctx] := by
  cases selector with
  | bit input => cases path <;> rfl
  | outcome input => cases path <;> rfl

end

end QuantumAlg.Gate.ClassicalMask.Selector
