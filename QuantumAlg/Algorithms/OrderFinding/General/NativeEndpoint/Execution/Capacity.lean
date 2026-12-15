/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint

/-! # The capacity-indexed original borrowed-input program -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

/-- Source width and word capacity fix the complete measured and recovered execution. -/
@[expose, reducible] public def algorithm {width : Nat}
    (_spec : ClassicalAlgorithms.Modular.ModulusSpec width) (t : Nat) :=
  SourceRuntimeEndpoint.algorithm t width

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
