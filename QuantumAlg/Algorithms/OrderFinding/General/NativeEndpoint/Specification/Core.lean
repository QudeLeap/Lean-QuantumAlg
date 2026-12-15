/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
public import QuantumAlg.Algorithms.OrderFinding.General.Recovery.Specification
import all QuantumAlg.Algorithms.OrderFinding.General.Runtime.Endpoint
import all QuantumAlg.Algorithms.OrderFinding.General.NativeEndpoint

/-! # General order finding on the original stored modulus and base -/

namespace QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint

noncomputable section

/-- The finite recovered word is successful exactly when it contains the true order. -/
@[expose] public def SuccessfulOutcome (r : Nat) {t : Nat}
    (output : CShape.Value (SourceRuntimeEndpoint.resultShape t)) : Prop :=
  output = .optionSome (CShape.wordOfNat (t + 1) r)

/-- The source success probability depends only on the mathematical order. -/
@[expose] public def successLB (order : Nat) := SourceRuntimeEndpoint.successLB order

/-- The public modulus certificate supplies capacities for the granted source query. -/
public lemma sourceAccess {width : Nat}
    (spec : ClassicalAlgorithms.Modular.ModulusSpec width) (x t : Nat) :
    ModExpOracleAccess spec.modulus x t width :=
  SourceRuntimeEndpoint.sourceAccess spec x t

end

end QuantumAlg.OrderFinding.ShorSourceJoint.SourceNativeEndpoint
