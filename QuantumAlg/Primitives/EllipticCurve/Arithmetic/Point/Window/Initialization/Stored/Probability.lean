/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Initialization.Stored
import all QuantumAlg.Core.Execution.Probability
import all QuantumAlg.Core.Execution.Classical.Pushforward

/-! # Actual paid coordinate load preserves complete Store events. -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Initialization.Stored
open Execution
open scoped BigOperators
noncomputable section
local instance {A : Type} : DecidableEq A := Classical.decEq A

lemma code_store_event_mass {ctx : RuntimeCtx .quantum} {width : Nat}
    (bank : OwnedBank ctx) (physical : QubitLayout (encoding width).width)
    (positions : Fin (width + width) ↪ Fin bank.count)
    (placement : ∀ index, physical.toQuantum.wire ((Initialization.word width).bit index).wire =
      bank.layout.wire (positions index))
    (sameWires : physical.toQuantum.wires = ctx.quantumLayout.wires)
    (x y : CInputRef ctx (.unsignedWord width)) (services : ClassicalOracleModel)
    (environment : (EncodedBit.StoredWordInput.model services).Environment)
    (Reference : Register) {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (event : Store ctx → Bool) :
    let returned := (code bank physical positions placement x y services).execute
      environment Reference state
    (∑ record, if event record.1 = true then (returned.block record).mass else 0) =
      ∑ record, if event record.1 = true then (state.block record).mass else 0 := by
  obtain ⟨path, actual⟩ := code_execute bank physical positions placement sameWires
    x y services environment
  dsimp only
  rw [← ExecutionState.mapClassical_block_mass, ← ExecutionState.mapClassical_block_mass]
  rw [actual Reference state, ExecutionState.executionState_mapClassical_comp_instances,
    ExecutionState.mapClassical_block_mass, ExecutionState.mapClassical_block_mass]
  simp only [Function.comp_def, ExecutionState.applyUnitary_block_mass]

end
end Initialization.Stored
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
