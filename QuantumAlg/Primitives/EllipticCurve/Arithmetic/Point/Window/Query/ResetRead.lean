/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Operands
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Built
import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Query.Sparse.Sequence.Continuation.Field.Point.Instrument.Common.Factory.Schedule.Reference.Generic.G4.Common.PreparedReset.Allocation

/-! # Native paid qubit reset preserves disjoint stored reads -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source

open Execution Query.Sparse.Source.PreparedReset
open QuantumFourierTransform.Semiclassical.Window

noncomputable section

private lemma nested_nonzero_term {A B : Type} [Fintype A] [Fintype B]
    (terms : A → B → ℂ) (live : (∑ a, ∑ b, terms a b) ≠ 0) :
    ∃ a b, terms a b ≠ 0 := by
  classical
  by_contra none
  apply live
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_contra term
  exact none ⟨a, b, term⟩

variable {ctx : RuntimeCtx .quantum} {Reference : Register} {shape : CShape}
  (read : CInputRef ctx shape) (valid : shape.Value → Prop)

private lemma map_preserves_read_support {H J : Type} [Fintype H] [Fintype J]
    {decision : DecidableEq (Store ctx × J)}
    (state : State ctx Reference H) (update : Store ctx × H → Store ctx × J)
    (preserves : ∀ entry, (update entry).1.read read = entry.1.read read)
    (supported : ReadSupport state read valid) :
    ReadSupport (@ExecutionState.mapClassical _ _ _ _ _ decision state update) read valid := by
  intro result positive
  let output := @ExecutionState.mapClassical _ _ _ _ _ decision state update
  obtain ⟨row, live⟩ := density_has_live_diagonal (output.block result) positive
  obtain ⟨prior, same, priorLive⟩ := live_map_source state update result row live
  have found := supported prior ((state.block prior).mass_pos_of_diagonal_ne_zero row priorLive)
  rw [← same, preserves]
  exact found

variable (services : ClassicalOracleModel) (environment : (Call.Control.model services).Environment)

private lemma valid_after_unrelated_write {written : CShape}
    (original returned : Store ctx) (target : CWriteRef ctx written) (value : written.Value)
    (separate : target.key ∉ read.storageKeys)
    (same : original.write target value = returned)
    (checked : valid (original.read read)) : valid (returned.read read) := by
  have unchanged := Store.read_write_of_not_mem_storageKeys original target value read separate
  exact (congrArg valid
    ((congrArg (fun store : Store ctx => store.read read) same.symm).trans unchanged)).mpr checked

private lemma reset_preserves_read_support
    (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations AlgorithmGate.model .empty ctx.quantumLayout wire)
    (separate : output.key ∉ read.storageKeys)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ReadSupport state read valid) :
    ReadSupport ((QuditShift.resetCircuit wire output realizations BitWord.model services
      false).execute environment Reference state) read valid := by
  classical
  intro result positive
  let reset := QuditShift.resetCircuit wire output realizations BitWord.model services false
  obtain ⟨⟨basis, reference⟩, live⟩ := density_has_live_diagonal
    ((reset.execute environment Reference state).block result) positive
  rw [QuditShift.Recorded.block_entry wire output realizations environment state result
    basis basis reference reference] at live
  obtain ⟨prior, outcome, term⟩ := nested_nonzero_term _ live
  split_ifs at term with same targetZero
  · have mass := (state.block prior).mass_pos_of_diagonal_ne_zero
      (Function.update basis wire outcome, reference) term
    have checked := supported prior mass
    have stored : prior.1.write output (.finite outcome) = result.1 := congrArg Prod.fst same
    exact valid_after_unrelated_write read valid prior.1 result.1 output
      (.finite outcome) separate stored checked
  all_goals exact (term rfl).elim

private lemma reset_range_preserves_reads (count : Nat)
    (wires : Fin count → Fin ctx.systemCount)
    (output : ∀ bit, CWriteRef ctx (.finite (ctx.quantumLayout.wire (wires bit)).dimension))
    (realizations : ∀ bit,
      QuditShift.Realizations AlgorithmGate.model .empty ctx.quantumLayout (wires bit))
    (separate : ∀ bit, (output bit).key ∉ read.storageKeys)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : ReadSupport state read valid) :
    ReadSupport ((Circuit.forRange count (fun bit =>
      QuditShift.resetCircuit (wires bit) (output bit) (realizations bit) BitWord.model services
        false)).execute environment Reference state) read valid := by
  classical
  induction count generalizing History with
  | zero =>
    simp only [Circuit.forRange, Circuit.execute_id_mapClassical]
    exact map_preserves_read_support read valid state _ (fun _ => rfl) supported
  | succ count ih =>
    simp only [Circuit.forRange, Circuit.execute_seq]
    have first := reset_preserves_read_support read valid services environment
      (wires 0) (output 0) (realizations 0) (separate 0) state supported
    have rest := ih (fun bit => wires bit.succ) (fun bit => output bit.succ)
      (fun bit => realizations bit.succ) (fun bit => separate bit.succ) _ first
    exact map_preserves_read_support read valid _ _ (fun _ => rfl) rest


end

end Query.Sparse.Source
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
