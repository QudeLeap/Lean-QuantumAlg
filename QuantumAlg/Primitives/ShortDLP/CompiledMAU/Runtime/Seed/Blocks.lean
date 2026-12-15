/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Core.Execution.Basis.Seeded

/-! # Reusable seed for every complete store-reference block -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

noncomputable section

open Execution

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)

/-- An internal invariant of the actual complete store-reference blocks on the owned bank. -/
abbrev HasSeedBlocks (N : Nat) {Reference : Register} {History : Type} [Fintype History]
    (state : State ctx Reference History) : Prop :=
  BasisSeeded.Holds ((RuntimePlacement.basisEquiv m ell width sameWires).symm
    (CompiledMAU.reloadLabel m ell width N)) state

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
