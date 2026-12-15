/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.State
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Packing.Parent
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Measured.Readout.Born
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Recycling.Source.Context

/-! # Original parent-store observation kernel for one measured short-DLP round -/

namespace QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Round

noncomputable section

open Execution
open scoped BigOperators

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable (base : RuntimeCtx .quantum) (m ell width : Nat)

/-- The unchanged original source weights transport a weight on the actual packed parent Store. -/
def parentReferenceKernel {shape : CShape} (parameter : CInputRef base shape)
    (modulus : BitVec width) [NeZero modulus.toNat]
    (generator target : shape.Value → (ZMod modulus.toNat)ˣ)
    (result : CWriteRef base (.bits (resultBits m ell)))
    (weight : Store base → ℂ) (stored : Store base) : ℂ :=
  ∑ readout : MemberReadouts m ell,
    let frequency := measuredMemberFrequencies m ell readout
    weight (stored.write result
      (Packing.packedReadoutValue m ell (memberReadoutValue m ell readout))) *
      (memberFourierWeight m ell width modulus (generator (stored.read parameter))
        (target (stored.read parameter)) frequency.1 frequency.2 : ℂ)

end

end QuantumAlg.ShortDLP.CompiledMAU.Recycling.Measured.Round
