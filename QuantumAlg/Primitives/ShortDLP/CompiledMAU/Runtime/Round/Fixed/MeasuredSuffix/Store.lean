/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Core.Execution.Store.History
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Reload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Placement
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.ResetReload
import all QuantumAlg.Primitives.ShortDLP.CompiledMAU.Runtime.Round.Fixed.Depth

/-! # The charged measured suffix reloads the source seed on each actual packed Store -/

namespace QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed

open Execution

noncomputable section

local instance {A : Type} : DecidableEq A := Classical.decEq A

variable {ctx : RuntimeCtx .quantum} (m ell width : Nat)
  (sameWires : ctx.quantumWires = (runtimeLayout m ell width).wires)
  (N : Nat)
  (cells : Fin (resultBits m ell width) → CWriteRef ctx (.finite 2))
  (result : CWriteRef ctx (.bits (resultBits m ell width)))

/-- The actual packed reference coefficient is retained at the next round's local seed. -/
lemma measuredSuffix_store_entry {Reference : Register} {History : Type} [Fintype History]
    (environment : model.Environment)
    (state : State ctx Reference (model.HiddenState × History)) (original : Store ctx)
    (left right : ctx.register.Index) (leftRef rightRef : Reference.Index) :
    let measure : Circuit model ctx ctx := Circuit.measurementSequence
      (readouts m ell width sameWires cells)
    let pack : Circuit model ctx ctx := BitWord.instruction (packing m ell width cells result)
    let packed := (measure.seq pack).execute environment Reference state
    let seed := (RuntimePlacement.basisEquiv m ell width sameWires).symm
      (CompiledMAU.reloadLabel m ell width N)
    (ExecutionState.filterClassical
      ((measuredSuffix m ell width sameWires N cells result).execute environment Reference state)
      (fun entry => entry.1 = original)).quantumMarginal.matrix
        (left, leftRef) (right, rightRef) =
      NormalizedVector.ket (R := ctx.register) seed left *
        (∑ basis : ctx.register.Index,
          (packed.filterClassical (fun entry => entry.1 = original)).quantumMarginal.matrix
            (basis, leftRef) (basis, rightRef)) *
        star (NormalizedVector.ket (R := ctx.register) seed right) := by
  intro measure pack packed seed
  let finish := resetReload m ell width sameWires N
  have associated := Circuit.seq_assoc_store_marginal measure pack finish
    environment state original
  have recorded :
      (ExecutionState.filterClassical
        (((measure.seq pack).seq finish).execute environment Reference state)
        (fun entry => entry.1 = original)).quantumMarginal =
      (ExecutionState.filterClassical (finish.execute environment Reference packed)
        (fun entry => entry.1 = original)).quantumMarginal := by
    rw [Circuit.execute_seq]
    erw [State.mapHistory_store_marginal]
  have same := associated.trans recorded
  exact (congrArg (fun density : DensityOperator (ctx.register.prod Reference) =>
    density.matrix (left, leftRef) (right, rightRef)) same).trans
    (shortDLP_runtimeResetReload_store_entry (environment := environment) m ell width
      sameWires N packed original left right leftRef rightRef)

end

end QuantumAlg.ShortDLP.CompiledMAU.RuntimeRound.Fixed
