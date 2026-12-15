/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Store.History
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResultWidth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Depth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.MeasuredSuffix.Reference

/-! # Per-Store reference entries after a paid member and the original measured suffix -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed

open Execution

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- The original reset and reload preserve the packed reference fiber of the actual paid member. -/
private lemma member_then_measuredSuffix_store_reference_entry
    {ctx : RuntimeCtx .quantum} (m ell width : Nat)
    (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)
    (N : Nat) (paid : Circuit model ctx ctx)
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width)))
    {Reference : Register} {History : Type} [Fintype History]
    (environment : model.Environment) (state : State ctx Reference (model.HiddenState × History))
    (original : Store ctx) (left right : ctx.register.Index) (leftRef rightRef : Reference.Index) :
    let suffix := measuredSuffix m ell width sameWires N cells result
    let reached := paid.execute environment Reference state
    let seed := (RuntimePlacement.basisEquiv m ell width sameWires).symm
      (CompiledMAU.reloadLabel m ell width N)
    (((paid.seq suffix).execute environment Reference state).filterClassical
      (fun entry => entry.1 = original)).quantumMarginal.matrix (left, leftRef) (right, rightRef) =
      NormalizedVector.ket (R := ctx.register) seed left *
        ExecutionState.referenceFiberSum reached (fun entry basis =>
          if packedBasisStore m ell width sameWires cells result entry.1 basis = original
          then 1 else 0) leftRef rightRef *
        star (NormalizedVector.ket (R := ctx.register) seed right) := by
  intro suffix reached seed
  have chronological :
      (((paid.seq suffix).execute environment Reference state).filterClassical
        (fun entry => entry.1 = original)).quantumMarginal =
      ((suffix.execute environment Reference reached).filterClassical
        (fun entry => entry.1 = original)).quantumMarginal := by
    rw [Circuit.execute_seq]
    erw [State.mapHistory_store_marginal]
  exact (congrArg (fun density : DensityOperator (ctx.register.prod Reference) =>
    density.matrix (left, leftRef) (right, rightRef)) chronological).trans
      (measuredSuffix_store_reference_entry m ell width sameWires N cells result environment
        reached original left right leftRef rightRef)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed
