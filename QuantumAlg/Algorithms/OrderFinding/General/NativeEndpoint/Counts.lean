/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Endpoint
public import QuantumAlg.Core.Base.Accounting.ResourcePool
public import QuantumAlg.Util.Nat.ChooseTwo
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Coordinates
import all QuantumAlg.Algorithms.OrderFinding.Sampling.Native.Resources
import all QuantumAlg.Core.Execution.Trace

/-! # Source-query and measurement counts of actual general order finding -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

/-- The complete actual execution invokes exactly one declared source query. -/
public lemma generalOrderFinding_algorithm_modExpCount {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat)
    (path : (algorithm spec t).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.Framed.model t width)
      (.oracle UnitarySource.Coordinate.ordinary)
      ((algorithm spec t).run.code.resourcePool path) = 1 :=
  (SourceRuntimeEndpoint.code_count_nonclassical t width path
    (.oracle UnitarySource.Coordinate.ordinary) (fun operation => by simp)).trans (by
      simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget])

/-- The complete actual execution contains the original measured phase word. -/
public lemma generalOrderFinding_algorithm_measurementCount {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat)
    (path : (algorithm spec t).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.Framed.model t width) (.measurement (2 : ℕ+))
      ((algorithm spec t).run.code.resourcePool path) = t :=
  (SourceRuntimeEndpoint.code_count_nonclassical t width path (.measurement (2 : ℕ+))
    (fun operation => by simp)).trans (by
      simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget])

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
