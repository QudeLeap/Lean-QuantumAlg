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

/-! # Native peripheral gate counts of actual general order finding -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

/-- The complete execution has the native single-qubit expansion of the source sampler. -/
public lemma generalOrderFinding_algorithm_singleQubitCount {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat)
    (path : (algorithm spec t).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.Framed.model t width) (.gate .singleQubit)
      ((algorithm spec t).run.code.resourcePool path) = 2 * t + 3 * t.choose 2 :=
  (SourceRuntimeEndpoint.code_count_nonclassical t width path (.gate .singleQubit)
    (fun operation => by simp)).trans (by
      simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget])

/-- Controlled phases and swaps retain their actual CNOT expansion. -/
public lemma generalOrderFinding_algorithm_cnotCount {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat)
    (path : (algorithm spec t).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.Framed.model t width) (.gate .cnot)
      ((algorithm spec t).run.code.resourcePool path) = 2 * t.choose 2 + 3 * (t / 2) :=
  (SourceRuntimeEndpoint.code_count_nonclassical t width path (.gate .cnot)
    (fun operation => by simp)).trans (by
      simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget])

/-- Any Toffoli work belongs to the sealed source oracle. -/
public lemma generalOrderFinding_algorithm_toffoliCount {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat)
    (path : (algorithm spec t).run.code.Path) :
    ResourcePool.count (model := Sampling.Native.Framed.model t width) (.gate .toffoli)
      ((algorithm spec t).run.code.resourcePool path) = 0 :=
  (SourceRuntimeEndpoint.code_count_nonclassical t width path (.gate .toffoli)
    (fun operation => by simp)).trans (by
      simp [Sampling.Native.eventBudget, Sampling.Native.unitaryBudget])

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
