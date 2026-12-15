/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Specification
public import QuantumAlg.Util.Order.Finding
public import QuantumAlg.Algorithms.OrderFinding.Oracle
public import QuantumAlg.Core.Base.Accounting.Space
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint.Specification
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Space
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Input
import all QuantumAlg.Core.Base.Accounting.Context
import all QuantumAlg.Core.Base.Accounting.Space

/-! # Independent resource coordinates of the actual general-order entrypoint -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

/-- The original resident budget also covers the directly read modulus during recovery. -/
public lemma generalOrderFinding_problem_resident_classical {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    (problem spec x t).resources.resident .classicalBits =
      12 * t + 3 * width + 15 + max (t + 1) (8 * width + 2) := by
  simp [problem, SpacePool.spacePool_apply_ofCounts]

/-- Auxiliary classical capacity omits both caller-owned input words. -/
public lemma generalOrderFinding_problem_auxiliary_classical {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    (problem spec x t).resources.auxiliary .classicalBits =
      12 * t + 2 * width + 15 + max (t + 1) (8 * width + 2) := by
  simp [problem, SpacePool.spacePool_apply_ofCounts]

/-- The complete run owns only the source phase and target quantum systems. -/
public lemma generalOrderFinding_problem_resident_quantum {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat)
    (dimension : ℕ+) :
    (problem spec x t).resources.resident (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then t + width else 0 := by
  simp [problem, SpacePool.spacePool_apply_ofCounts]

/-- All sample quantum systems are fresh and charged as auxiliary systems. -/
public lemma generalOrderFinding_problem_auxiliary_quantum {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat)
    (dimension : ℕ+) :
    (problem spec x t).resources.auxiliary (.quantumSystems dimension) =
      if (2 : ℕ+) = dimension then t + width else 0 := by
  simp [problem, SpacePool.spacePool_apply_ofCounts]

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
