/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import QuantumAlg.Core.Execution.Classical.Pushforward.Source
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Recorded
import all QuantumAlg.Core.Execution.Classical.Composition.Range.Record
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # Prepared-basis support on the actual recorded reset range -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Query.Sparse.Source.PreparedReset

open Execution
noncomputable section

attribute [local instance] Classical.decEq

variable {ctx : RuntimeCtx .quantum} {Reference : Register}
  (valid : Store ctx → Prop) (label : Store ctx → ctx.quantumLayout.Basis)

/-- A nonzero diagonal observes its own original Store and prepared physical label. -/
private def Supported {History : Type} [Fintype History]
    (state : State ctx Reference History) : Prop :=
  ∀ entry basis reference, (state.block entry).matrix (basis, reference) (basis, reference) ≠ 0 →
    valid entry.1 ∧ basis = label entry.1

private lemma map_supported {History Later : Type} [Fintype History] [Fintype Later]
    {decision : DecidableEq (Store ctx × Later)}
    (state : State ctx Reference History) (update : Store ctx × History → Store ctx × Later)
    (keepsStore : ∀ entry, (update entry).1 = entry.1) (supported : Supported valid label state) :
    Supported valid label (@ExecutionState.mapClassical _ _ _ _ _ decision state update) := by
  intro returned basis reference live
  obtain ⟨entry, matchRecord, incoming⟩ :=
    @ExecutionState.mapClassical_matrix_entry_ne_zero_source _ _ _ _ decision _
      state update returned (basis, reference) (basis, reference) live
  have same : returned.1 = entry.1 :=
    (congrArg Prod.fst matchRecord).symm.trans (keepsStore entry)
  rw [same]
  exact supported entry basis reference incoming

variable {gates : GateModel} {oracles : OracleModel} {operations : ClassicalOpModel}
  {services : ClassicalOracleModel}
  (environment : (ExecutionModel.quantum gates oracles operations services).Environment)

/-- The real zero reset preserves prepared support already zero on its target. -/
private lemma reset_supported (wire : Fin ctx.systemCount)
    (output : CWriteRef ctx (.finite (ctx.quantumLayout.wire wire).dimension))
    (realizations : QuditShift.Realizations gates oracles ctx.quantumLayout wire)
    (zero : ∀ store, valid store → label store wire = 0)
    (written : ∀ store outcome, valid store → valid (store.write output (.finite outcome)))
    (sameLabel : ∀ store outcome, valid store →
      label (store.write output (.finite outcome)) = label store)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : Supported valid label state) :
    Supported valid label ((QuditShift.resetCircuit wire output realizations operations
      services false).execute environment Reference state) := by
  classical
  intro returned basis reference live
  by_contra unsupported
  apply live
  rw [QuditShift.Recorded.block_entry wire output realizations environment state returned
    basis basis reference reference]
  apply Finset.sum_eq_zero
  intro entry _
  apply Finset.sum_eq_zero
  intro outcome _
  split_ifs with matchRecord targetZero
  · by_contra incoming
    obtain ⟨good, coordinate⟩ := supported entry (Function.update basis wire outcome)
      reference incoming
    have observedZero : outcome = 0 := by
      simpa only [Function.update_self] using (congrFun coordinate wire).trans (zero entry.1 good)
    have unmodified : Function.update basis wire outcome = basis := by
      funext position
      by_cases same : position = wire
      · subst position
        rw [Function.update_self, observedZero, targetZero.1]
      · exact Function.update_of_ne same outcome basis
    have store : entry.1.write output (.finite outcome) = returned.1 :=
      congrArg Prod.fst matchRecord
    apply unsupported
    rw [← store, sameLabel entry.1 outcome good]
    exact ⟨written entry.1 outcome good, unmodified.symm.trans coordinate⟩
  · rfl
  · rfl

/-- The same measured program keeps support through each actual record and sequence path. -/
private lemma range_supported (count : Nat)
    (wires : Fin count → Fin ctx.systemCount)
    (output : ∀ index, CWriteRef ctx (.finite (ctx.quantumLayout.wire (wires index)).dimension))
    (realizations : ∀ index, QuditShift.Realizations gates oracles ctx.quantumLayout (wires index))
    (zero : ∀ index store, valid store → label store (wires index) = 0)
    (written : ∀ index store outcome, valid store →
      valid (store.write (output index) (.finite outcome)))
    (sameLabel : ∀ index store outcome, valid store →
      label (store.write (output index) (.finite outcome)) = label store)
    {History : Type} [Fintype History]
    (state : State ctx Reference (services.HiddenState × History))
    (supported : Supported valid label state) :
    Supported valid label ((Circuit.forRange count (fun index =>
      QuditShift.resetCircuit (wires index) (output index) (realizations index) operations
        services false)).execute environment Reference state) := by
  induction count generalizing History with
  | zero =>
    simp only [Circuit.forRange, Circuit.execute_id_mapClassical]
    exact map_supported valid label state (fun entry => (entry.1, (entry.2.1, (entry.2.2, ()))))
      (fun _ => rfl) supported
  | succ count ih =>
    simp only [Circuit.forRange, Circuit.execute_seq]
    have first := reset_supported valid label environment (wires 0) (output 0) (realizations 0)
      (zero 0) (written 0) (sameLabel 0) state supported
    have rest := ih (fun index => wires index.succ) (fun index => output index.succ)
      (fun index => realizations index.succ) (fun index => zero index.succ)
      (fun index => written index.succ) (fun index => sameLabel index.succ) _ first
    exact map_supported valid label _ _ (fun _ => rfl) rest

end

end Query.Sparse.Source.PreparedReset
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
