/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

public import QuantumAlg.Algorithms.OrderFinding.Oracle
public import QuantumAlg.Core.Algorithm.ClassicalOp

/-! # Independent exact-grid acceptance and the original source witness -/

namespace QuantumAlg.OrderFinding.Exact.NativeEndpoint

noncomputable section

/-- An unsigned output lies on the exact dyadic order grid. -/
@[expose] public def SuccessfulOutcome (r : Nat) {t : Nat}
    (output : CShape.Value (.unsignedWord t)) : Prop :=
  match output with
  | .unsignedWord word =>
      ∃ sample : Fin r, word.val = sample.val * (2 ^ t / r)

/-- The unknown order and the source access assumptions belong only to the specification. -/
public structure Witness (N x t width : Nat) where
  /-- The least positive modular order asserted by the source instance. -/
  order : Nat
  /-- Source capacity and positivity assumptions for the declared modular operator. -/
  access : ModExpOracleAccess N x t width

end

end QuantumAlg.OrderFinding.Exact.NativeEndpoint
