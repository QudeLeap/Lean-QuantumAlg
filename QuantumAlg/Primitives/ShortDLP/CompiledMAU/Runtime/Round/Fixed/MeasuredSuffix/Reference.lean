/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed.StoreCoefficient
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResultWidth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.MeasuredSuffix.Store

/-! # The original packed fiber survives the measured suffix at the actual reloaded seed -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed

open Execution

noncomputable section

/-- Keep the actual packed Store reference entry and the two physical seed coordinates. -/
private abbrev measuredSuffix_store_reference_entry
    {ctx : RuntimeCtx .quantum} (m ell width : Nat)
    (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)
    (N : Nat) (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width)))
    {Reference : Register} {History : Type} [Fintype History]
    (environment : model.Environment) (state : State ctx Reference (model.HiddenState × History))
    (original : Store ctx) (left right : ctx.register.Index) (leftRef rightRef : Reference.Index) :=
  let seed := (RuntimePlacement.basisEquiv m ell width sameWires).symm
    (CompiledMAU.reloadLabel m ell width N)
  let fromSuffix := measuredSuffix_store_entry m ell width sameWires N cells result
    environment state original left right leftRef rightRef
  let fromPacked := shortDLP_runtimePacked_store_reference_coefficient
    m ell width sameWires cells result environment state original leftRef rightRef
  fromSuffix.trans (congrArg (fun coefficient : ℂ =>
    NormalizedVector.ket (R := ctx.register) seed left * coefficient *
      star (NormalizedVector.ket (R := ctx.register) seed right)) fromPacked)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed
