/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Measurement.Fibers
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Packed
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResultWidth
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed

/-! # The packed Store coefficient used by the actual reset and reload -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound

open Execution Fixed

noncomputable section

local instance {Data : Type} : DecidableEq Data := Classical.decEq Data

/-- Express the packed Store's actual reference coefficient before the charged reset. -/
private lemma shortDLP_runtimePacked_store_reference_coefficient
    {ctx : RuntimeCtx .quantum} (m ell width : Nat)
    (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)
    (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
    (result : CWriteRef ctx (.bits (resultBits m ell width)))
    {Reference : Register} {History : Type} [Fintype History]
    (environment : model.Environment) (state : State ctx Reference (model.HiddenState × History))
    (original : Store ctx) (left right : Reference.Index) :
    let packed := (measuredPacking m ell width sameWires cells result).execute
      environment Reference state
    (∑ basis : ctx.register.Index,
      (packed.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
        (basis, left) (basis, right)) =
      ExecutionState.referenceFiberSum state (fun entry basis =>
        if packedBasisStore m ell width sameWires cells result entry.1 basis = original
        then 1 else 0) left right := by
  intro packed
  have coefficient := congrArg (fun matrix : HilbertOperator (ctx.register.prod Reference) =>
    ∑ basis : ctx.register.Index, matrix (basis, left) (basis, right))
      (BasisSeeded.store_matrix packed original).symm
  exact coefficient.trans
    (shortDLP_runtimePacked_joint_reference_entry (environment := environment) m ell width
      sameWires cells result state id original left right)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound
