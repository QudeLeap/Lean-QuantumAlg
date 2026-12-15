/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Conditional
import all QuantumAlg.Components.Classical.EllipticCurve.CandidateCheck.Native.Sampling.Failure

/-! # A later fixed retry cannot overwrite an already accepted result -/

namespace QuantumAlg.Circuit

noncomputable section

open Execution
open ClassicalRoutines.EllipticCurve.CandidateCheck.Native
open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private lemma positive_store_mapHistory {kind : ProblemKind} {ctx : RuntimeCtx kind}
    {Reference : Register} {First Last : Type} [Fintype First] [Fintype Last]
    (state : State ctx Reference First) (update : First → Last)
    (property : Store ctx → Prop)
    (supported : ∀ entry, 0 < (state.block entry).mass → property entry.1)
    (result : Store ctx × Last)
    (positive : 0 < ((state.mapHistory update).block result).mass) : property result.1 := by
  by_contra wrong
  have zero : ((state.mapHistory update).block result).mass = 0 := by
    rw [State.mapHistory, ExecutionState.mapClassical_block_mass]
    apply Finset.sum_eq_zero
    intro before _
    split_ifs with found
    · apply le_antisymm ?_ (state.block before).mass_nonneg
      apply le_of_not_gt
      intro live
      exact wrong ((congrArg Prod.fst found) ▸ supported before live)
    · rfl
  exact (ne_of_gt positive) zero

variable {model : ExecutionModel} {ctx : RuntimeCtx model.kind} {Reference : Register}
  {History : Type} [Fintype History]
  (environment : model.Environment) (input : CInputRef ctx .bit)
  (other : Circuit model ctx ctx) (state : State ctx Reference (model.HiddenState × History))

private abbrev truePart :=
  state.selectClassical (fun entry => (entry.1.read input).toBool) true

/-- The matching identity arm returns the original Store and the true branch tag. -/
private lemma execute_retry_preserve_true :
    let accepted := truePart input state
    ((Circuit.ifBit input (.id ctx) other).execute environment Reference accepted) =
      State.mapHistory (ctx := ctx) (Reference := Reference) accepted
        (fun h => (h.1, (h.2, Sum.inl ()))) := by
  dsimp only
  rw [ifBit_execute_on_fiber]
  simp only [conditionalClassicalPart, execute_id_mapClassical, State.mapHistory]
  rw [ExecutionState.executionState_mapClassical_comp_instances (result := inferInstance)]
  exact ExecutionState.executionState_mapClassical_congr (truePart input state) rfl

private lemma retry_accepted_stable :
    let accepted := truePart input state
    let returned := (Circuit.ifBit input (.id ctx) other).execute environment Reference accepted
    ∀ entry, 0 < (returned.block entry).mass → (entry.1.read input).toBool = true := by
  dsimp only
  rw [execute_retry_preserve_true]
  intro entry positive
  exact positive_store_mapHistory (truePart input state) _
    (fun store => (store.read input).toBool = true)
    (fun original live =>
      selected_supported state (fun record => (record.1.read input).toBool) true original live)
    entry positive

/-- The false fiber runs the actual paid child with its original Store and result observation. -/
private lemma retry_false_effect :
    let pending := state.selectClassical (fun entry => (entry.1.read input).toBool) false
    ∀ effect : Store ctx → Effect (ctx.register.prod Reference),
      ((Circuit.ifBit input (.id ctx) other).execute environment Reference pending).effectWeight
        (fun entry => effect entry.1) =
      (other.execute environment Reference pending).effectWeight (fun entry => effect entry.1) := by
  dsimp only
  intro effect
  rw [ifBit_execute_on_fiber]
  let pending := state.selectClassical (fun entry => (entry.1.read input).toBool) false
  let paid := other.execute environment Reference pending
  let tagged (entry : model.HiddenState × (History × other.Path)) :
      model.HiddenState × (History × (Unit ⊕ other.Path)) :=
    (entry.1, (entry.2.1, Sum.inr entry.2.2))
  exact State.effectWeight_mapHistory paid tagged (fun entry => effect entry.1)

end

end QuantumAlg.Circuit
