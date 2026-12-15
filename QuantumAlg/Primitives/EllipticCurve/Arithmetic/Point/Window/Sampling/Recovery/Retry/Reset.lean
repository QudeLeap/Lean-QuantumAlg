/-
Copyright (c) 2026 QudeLeap. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QudeLeap Team
-/

module

import all QuantumAlg.Primitives.EllipticCurve.Arithmetic.Point.Window.Sampling.Recovery.Retry.Preparation
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Recorded
import all QuantumAlg.Components.QuditShift.Reset.Circuit.Sequence.State
import all QuantumAlg.Core.Base.State.Density.BasisSupport
import all QuantumAlg.Core.Execution.Basis.Seeded
import all QuantumAlg.Core.Execution.Composition.Identity

/-! # The actual measured reset returns zero on the whole reused bank -/

namespace QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
namespace Sampling.Recovery

noncomputable section

open Execution EncodedBit
open scoped BigOperators

local instance {Label : Type} : DecidableEq Label := Classical.decEq Label

private instance resetDimensionNeZero (dimension : ℕ+) : NeZero (dimension : Nat) :=
  ⟨Nat.ne_of_gt dimension.property⟩

variable {ctx : RuntimeCtx .quantum} {systems : Nat} {services : ClassicalOracleModel}
  (physical : QubitLayout systems) (same : physical.toQuantum.wires = ctx.quantumLayout.wires)
  (result : CWriteRef ctx (.finite 2))

private abbrev resetWire (wire : Fin ctx.systemCount) :
    Circuit (StoredWordInput.model services) ctx ctx false :=
  QuditShift.resetCircuit wire (QubitReadouts.outputAt _ (fullReset_qubit physical same wire)
    result) (QuditShift.qubitRealizations _ _ (fullReset_qubit physical same wire) .empty)
    BitWord.model services false

private abbrev resetRange (count : Nat) (wires : Fin count → Fin ctx.systemCount) :
    Circuit (StoredWordInput.model services) ctx ctx false :=
  Circuit.forRange count fun index => resetWire (services := services) physical same result
    (wires index)

variable (environment : (StoredWordInput.model services).Environment)
  {R : Register} {H : Type} [Fintype H]

private lemma resetWire_zero (wire : Fin ctx.systemCount)
    (state : State ctx R (services.HiddenState × H)) :
    QuditShift.WireSupported wire 0
      ((resetWire physical same result wire).execute environment R state) := by
  intro returned left right leftRef rightRef outside
  dsimp only [resetWire]
  rw [QuditShift.Recorded.block_entry]
  simp only [outside, false_and, ite_false, ite_self, Finset.sum_const_zero]

private lemma resetWire_keeps (wire focus : Fin ctx.systemCount)
    (state : State ctx R (services.HiddenState × H))
    (zero : QuditShift.WireSupported focus 0 state) :
    QuditShift.WireSupported focus 0
      ((resetWire physical same result wire).execute environment R state) := by
  by_cases equal : focus = wire
  · subst focus
    exact resetWire_zero physical same result environment wire state
  · intro returned left right leftRef rightRef outside
    dsimp only [resetWire]
    rw [QuditShift.Recorded.block_entry]
    apply Finset.sum_eq_zero
    intro before _
    apply Finset.sum_eq_zero
    intro measured _
    have sameZero := zero before (Function.update left wire measured)
      (Function.update right wire measured) leftRef rightRef
      (by simpa only [Function.update_of_ne equal] using outside)
    simp only [sameZero, ite_self]

private lemma reset_seq_zero (wire : Fin ctx.systemCount)
    (first second : Circuit (StoredWordInput.model services) ctx ctx false)
    (state : State ctx R (services.HiddenState × H))
    (support : QuditShift.WireSupported wire 0
      (second.execute environment R (first.execute environment R state))) :
    QuditShift.WireSupported wire 0 ((first.seq second).execute environment R state) := by
  rw [Circuit.execute_seq]
  exact QuditShift.supported_mapHistory wire 0 _ _ support

private lemma resetRange_keeps (count : Nat) (wires : Fin count → Fin ctx.systemCount)
    (wire : Fin ctx.systemCount) (state : State ctx R (services.HiddenState × H))
    (zero : QuditShift.WireSupported wire 0 state) :
    QuditShift.WireSupported wire 0
      ((resetRange physical same result count wires).execute environment R state) := by
  induction count generalizing H with
  | zero =>
      intro record left right leftRef rightRef outside
      rcases record with ⟨store, hidden, history, path⟩
      cases path
      change (((Circuit.id (allowAllocation := false) (model := StoredWordInput.model services)
        ctx).execute environment R state).block (store, (hidden, (history, ())))).matrix
          (left, leftRef) (right, rightRef) = 0
      rw [Circuit.execute_id_block]
      exact zero (store, (hidden, history)) left right leftRef rightRef outside
  | succ count rest =>
      apply reset_seq_zero environment wire (resetWire physical same result (wires 0))
        (resetRange physical same result count (fun i => wires i.succ)) state
      exact rest _ _ (resetWire_keeps physical same result environment (wires 0) wire state zero)

private lemma resetRange_zero (count : Nat) (wires : Fin count → Fin ctx.systemCount)
    (state : State ctx R (services.HiddenState × H)) (index : Fin count) :
    QuditShift.WireSupported (wires index) 0
      ((resetRange physical same result count wires).execute environment R state) := by
  induction count generalizing H with
  | zero => exact Fin.elim0 index
  | succ count rest =>
      refine Fin.cases ?_ (fun later => ?_) index
      · apply reset_seq_zero environment (wires 0) (resetWire physical same result (wires 0))
          (resetRange physical same result count (fun i => wires i.succ)) state
        exact resetRange_keeps physical same result environment count (fun i => wires i.succ)
          (wires 0) _ (resetWire_zero physical same result environment (wires 0) state)
      · apply reset_seq_zero environment (wires later.succ)
          (resetWire physical same result (wires 0))
          (resetRange physical same result count (fun i => wires i.succ)) state
        exact rest _ _ later

private abbrev zeroBank (ctx : RuntimeCtx .quantum) : ctx.quantumLayout.Basis :=
  fun _ => 0

/-- The real full reset establishes a zero seed on every retained output block. -/
private lemma fullBankReset_seeded (state : State ctx R (services.HiddenState × H)) :
    BasisSeeded.Holds (zeroBank ctx)
      ((fullBankReset physical same result services).execute environment R state) := by
  unfold fullBankReset
  rw [Circuit.execute_identity_embed]
  let body := resetRange (services := services) physical same result ctx.systemCount id
  let finished := body.execute environment R state
  change BasisSeeded.Holds (zeroBank ctx) finished
  have rowZero (entry : Store ctx × (services.HiddenState × (H × body.Path)))
      (left right : ctx.quantumLayout.Basis) (leftRef rightRef : R.Index)
      (outside : left ≠ zeroBank ctx) :
      (finished.block entry).matrix (left, leftRef) (right, rightRef) = 0 := by
    obtain ⟨wire, different⟩ : ∃ wire, left wire ≠ 0 := by
      by_contra absent
      push Not at absent
      exact outside (funext absent)
    exact resetRange_zero physical same result environment ctx.systemCount id state wire entry
      left right leftRef rightRef different
  intro store left right leftRef rightRef
  by_cases supported : left = zeroBank ctx ∧ right = zeroBank ctx
  · rcases supported with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right supported, ← BasisSeeded.store_matrix,
      ExecutionState.mapClassical_block_matrix, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro entry _
    rw [Matrix.ite_apply, Matrix.zero_apply]
    by_cases sameStore : entry.1 = store
    · rw [ite_eq_left sameStore]
      by_cases leftZero : left = zeroBank ctx
      · exact DensityOperator.column_zero_of_diagonal_zero (finished.block entry)
          (right, rightRef) (rowZero entry right right rightRef rightRef
            (fun rightZero => supported ⟨leftZero, rightZero⟩)) (left, leftRef)
      · exact rowZero entry left right leftRef rightRef leftZero
    · rw [ite_eq_right sameStore]

end

end Sampling.Recovery
end QuantumAlg.EllipticCurve.PrimeFieldShortWeierstrass.Arithmetic.Point.Window
